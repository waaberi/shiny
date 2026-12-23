use ast::{
    Block, Call, LValue, LocalRw, RValue, RcLocal, Select, Statement, Traverse,
};
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Clone)]
struct Helper {
    local: RcLocal,
    params: Vec<RcLocal>,
    body: RValue,
    counts: Vec<usize>,
    order: Vec<usize>,
}

fn count_param(params: &[RcLocal], local: &RcLocal) -> Option<usize> {
    params.iter().position(|p| p == local)
}

fn collect_pattern(
    value: &RValue,
    params: &[RcLocal],
    counts: &mut [usize],
    order: &mut Vec<usize>,
) -> bool {
    match value {
        RValue::Local(local) => {
            let Some(index) = count_param(params, local) else {
                return false;
            };
            counts[index] += 1;
            if !order.contains(&index) {
                order.push(index);
            }
            true
        }
        RValue::Literal(_) | RValue::Global(_) => true,
        RValue::Unary(unary) => collect_pattern(&unary.value, params, counts, order),
        RValue::Binary(binary) => {
            collect_pattern(&binary.left, params, counts, order)
                && collect_pattern(&binary.right, params, counts, order)
        }
        RValue::Index(index) => {
            collect_pattern(&index.left, params, counts, order)
                && collect_pattern(&index.right, params, counts, order)
        }
        RValue::Call(call) => {
            collect_pattern(&call.value, params, counts, order)
                && call
                    .arguments
                    .iter()
                    .all(|arg| collect_pattern(arg, params, counts, order))
        }
        RValue::MethodCall(method_call) => {
            collect_pattern(&method_call.value, params, counts, order)
                && method_call
                    .arguments
                    .iter()
                    .all(|arg| collect_pattern(arg, params, counts, order))
        }
        RValue::Table(table) => table.0.iter().all(|(key, value)| {
            key.as_ref()
                .is_none_or(|key| collect_pattern(key, params, counts, order))
                && collect_pattern(value, params, counts, order)
        }),
        _ => false,
    }
}

fn extract_helper(statement: &Statement) -> Option<Helper> {
    let Statement::Assign(assign) = statement else {
        return None;
    };
    if !assign.prefix || assign.left.len() != 1 || assign.right.len() != 1 {
        return None;
    }
    let LValue::Local(local) = &assign.left[0] else {
        return None;
    };
    let RValue::Closure(closure) = &assign.right[0] else {
        return None;
    };
    let function = closure.function.lock();
    if function.is_variadic || function.body.len() != 1 {
        return None;
    }
    let Statement::Return(ret) = &function.body[0] else {
        return None;
    };
    if ret.values.len() != 1 {
        return None;
    }
    let params = function.parameters.clone();
    if params.is_empty() {
        return None;
    }
    let mut counts = vec![0usize; params.len()];
    let mut order = Vec::new();
    let body = ret.values[0].clone();
    // Identity/trivial pass-through helpers match every expression in scope;
    // recovering them would recursively wrap the entire function body.
    if matches!(body, RValue::Local(_)) {
        return None;
    }
    if !collect_pattern(&body, &params, &mut counts, &mut order) {
        return None;
    }
    if counts.iter().any(|&c| c == 0) {
        return None;
    }
    Some(Helper {
        local: local.clone(),
        params,
        body,
        counts,
        order,
    })
}

fn is_simple_argument(value: &RValue) -> bool {
    match value {
        RValue::Local(_) | RValue::Literal(_) => true,
        RValue::Unary(unary) => is_simple_argument(&unary.value),
        RValue::Index(index) => {
            is_simple_argument(&index.left) && is_simple_argument(&index.right)
        }
        _ => false,
    }
}

fn match_pattern(
    pattern: &RValue,
    candidate: &RValue,
    helper: &Helper,
    bindings: &mut FxHashMap<RcLocal, RValue>,
) -> bool {
    match pattern {
        RValue::Local(local) => {
            if count_param(&helper.params, local).is_none() {
                return false;
            }
            let index = count_param(&helper.params, local).unwrap();
            if let Some(existing) = bindings.get(local) {
                return existing == candidate;
            }
            if helper.counts[index] > 1 && !is_simple_argument(candidate) {
                return false;
            }
            bindings.insert(local.clone(), candidate.clone());
            true
        }
        RValue::Literal(literal) => {
            matches!(candidate, RValue::Literal(other) if other == literal)
        }
        RValue::Unary(unary) => match candidate {
            RValue::Unary(candidate_unary) => {
                unary.operation == candidate_unary.operation
                    && match_pattern(&unary.value, &candidate_unary.value, helper, bindings)
            }
            _ => false,
        },
        RValue::Binary(binary) => match candidate {
            RValue::Binary(candidate_binary) => {
                binary.operation == candidate_binary.operation
                    && match_pattern(&binary.left, &candidate_binary.left, helper, bindings)
                    && match_pattern(&binary.right, &candidate_binary.right, helper, bindings)
            }
            _ => false,
        },
        RValue::Global(global) => {
            matches!(candidate, RValue::Global(other) if other.0 == global.0)
        }
        RValue::Index(index) => match candidate {
            RValue::Index(candidate_index) => {
                match_pattern(&index.left, &candidate_index.left, helper, bindings)
                    && match_pattern(&index.right, &candidate_index.right, helper, bindings)
            }
            _ => false,
        },
        RValue::Call(call) => match candidate {
            RValue::Call(candidate_call) => {
                call.arguments.len() == candidate_call.arguments.len()
                    && match_pattern(&call.value, &candidate_call.value, helper, bindings)
                    && call.arguments.iter().zip(candidate_call.arguments.iter()).all(
                        |(pattern, candidate)| {
                            match_pattern(pattern, candidate, helper, bindings)
                        },
                    )
            }
            _ => false,
        },
        RValue::MethodCall(method_call) => match candidate {
            RValue::MethodCall(candidate_call) => {
                method_call.method == candidate_call.method
                    && method_call.arguments.len() == candidate_call.arguments.len()
                    && match_pattern(&method_call.value, &candidate_call.value, helper, bindings)
                    && method_call.arguments.iter().zip(candidate_call.arguments.iter()).all(
                        |(pattern, candidate)| {
                            match_pattern(pattern, candidate, helper, bindings)
                        },
                    )
            }
            _ => false,
        },
        RValue::Table(table) => match candidate {
            RValue::Table(candidate_table) => {
                table.0.len() == candidate_table.0.len()
                    && table.0.iter().zip(candidate_table.0.iter()).all(|(p, c)| {
                        match (p.0.as_ref(), c.0.as_ref()) {
                            (None, None) => true,
                            (Some(_), None) | (None, Some(_)) => false,
                            (Some(pk), Some(ck)) => {
                                match_pattern(pk, ck, helper, bindings)
                                    && match_pattern(&p.1, &c.1, helper, bindings)
                            }
                        }
                    })
            }
            _ => false,
        },
        _ => false,
    }
}

fn try_recover(value: &RValue, helpers: &[Helper]) -> Option<RValue> {
    let mut matches = Vec::new();
    for helper in helpers {
        let mut bindings = FxHashMap::default();
        if !match_pattern(&helper.body, value, helper, &mut bindings) {
            continue;
        }
        if bindings.len() != helper.params.len() {
            continue;
        }
        // Preserve evaluation order when the helper body references parameters
        // in a different order than the parameter list, unless every argument
        // is side-effect free.
        let order_ok = helper.order.iter().copied().eq(0..helper.params.len())
            || helper
                .params
                .iter()
                .all(|p| bindings.get(p).is_some_and(is_simple_argument));
        if !order_ok {
            continue;
        }
        let args = helper
            .params
            .iter()
            .map(|p| bindings.get(p).cloned())
            .collect::<Option<Vec<_>>>();
        if let Some(args) = args {
            matches.push((helper.local.clone(), args));
        }
    }
    if matches.len() != 1 {
        return None; // no match or ambiguous helpers
    }
    let (local, args) = matches.pop().unwrap();
    Some(RValue::Call(Call::new(RValue::Local(local), args)))
}

fn recover_rvalue(value: &mut RValue, helpers: &[Helper]) {
    match value {
        RValue::Call(call) => {
            recover_rvalue(&mut call.value, helpers);
            for arg in &mut call.arguments {
                recover_rvalue(arg, helpers);
            }
        }
        RValue::MethodCall(method_call) => {
            recover_rvalue(&mut method_call.value, helpers);
            for arg in &mut method_call.arguments {
                recover_rvalue(arg, helpers);
            }
        }
        RValue::Table(table) => {
            for (key, val) in &mut table.0 {
                if let Some(key) = key {
                    recover_rvalue(key, helpers);
                }
                recover_rvalue(val, helpers);
            }
        }
        RValue::Index(index) => {
            recover_rvalue(&mut index.left, helpers);
            recover_rvalue(&mut index.right, helpers);
        }
        RValue::Unary(unary) => recover_rvalue(&mut unary.value, helpers),
        RValue::Binary(binary) => {
            recover_rvalue(&mut binary.left, helpers);
            recover_rvalue(&mut binary.right, helpers);
        }
        RValue::Closure(closure) => {
            let mut function = closure.function.lock();
            recover_block(&mut function.body, helpers);
        }
        RValue::Select(Select::Call(call)) => {
            recover_rvalue(&mut call.value, helpers);
            for arg in &mut call.arguments {
                recover_rvalue(arg, helpers);
            }
        }
        RValue::Select(Select::MethodCall(method_call)) => {
            recover_rvalue(&mut method_call.value, helpers);
            for arg in &mut method_call.arguments {
                recover_rvalue(arg, helpers);
            }
        }
        _ => {}
    }
    if let Some(replacement) = try_recover(value, helpers) {
        *value = replacement;
    }
}

fn recover_statement(statement: &mut Statement, helpers: &[Helper]) {
    for lvalue in statement.lvalues_mut() {
        if let LValue::Index(index) = lvalue {
            recover_rvalue(&mut index.left, helpers);
            recover_rvalue(&mut index.right, helpers);
        }
    }
    for rvalue in statement.rvalues_mut() {
        recover_rvalue(rvalue, helpers);
    }
    match statement {
        Statement::If(r#if) => {
            recover_block(&mut r#if.then_block.lock(), helpers);
            recover_block(&mut r#if.else_block.lock(), helpers);
        }
        Statement::While(r#while) => {
            recover_block(&mut r#while.block.lock(), helpers);
        }
        Statement::Repeat(repeat) => {
            recover_block(&mut repeat.block.lock(), helpers);
        }
        Statement::NumericFor(numeric_for) => {
            recover_block(&mut numeric_for.block.lock(), helpers);
        }
        Statement::GenericFor(generic_for) => {
            recover_block(&mut generic_for.block.lock(), helpers);
        }
        _ => {}
    }
}

fn recover_block(block: &mut Block, outer_helpers: &[Helper]) {
    let mut definitions: Vec<Option<Helper>> = Vec::with_capacity(block.0.len());
    let mut rejected: FxHashSet<RcLocal> = FxHashSet::default();
    for statement in &block.0 {
        let helper = extract_helper(statement);
        if let Some(helper) = &helper {
            for other in &block.0 {
                if std::ptr::eq(other, statement) {
                    continue;
                }
                if other
                    .values_written()
                    .iter()
                    .any(|local| *local == &helper.local)
                {
                    rejected.insert(helper.local.clone());
                }
            }
        }
        definitions.push(helper);
    }
    let mut helpers = outer_helpers.to_vec();
    for index in 0..block.0.len() {
        if let Some(helper) = definitions[index].take() {
            if !rejected.contains(&helper.local) {
                helpers.push(helper);
            }
            continue;
        }
        recover_statement(&mut block.0[index], &helpers);
    }
}

pub fn recover_inlined_calls(block: &mut Block) {
    recover_block(block, &[]);
}
