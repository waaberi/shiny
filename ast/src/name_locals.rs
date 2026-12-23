use itertools::Either;
use rustc_hash::{FxHashMap, FxHashSet};
use triomphe::Arc;

use crate::{
    BinaryOperation, Block, Literal, RValue, RcLocal, Statement, Traverse, UnaryOperation,
    Upvalue,
};

struct Namer {
    rename: bool,
    counter: usize,
    upvalues: FxHashSet<RcLocal>,
    used_names: FxHashSet<String>,
    type_hints: FxHashMap<RcLocal, String>,
}

const RESERVED_NAMES: &[&str] = &[
    "and", "break", "do", "else", "elseif", "end", "false", "for", "function", "if", "in",
    "local", "nil", "not", "or", "repeat", "return", "then", "true", "until", "while",
];

fn sanitize_hint(raw: &str) -> Option<String> {
    let raw = raw.trim();
    if raw.is_empty() || raw.len() > 48 {
        return None;
    }
    let bytes = raw.as_bytes();
    if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_') {
        return None;
    }
    if !bytes.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_') {
        return None;
    }
    let mut name = raw.to_string();
    if bytes[0].is_ascii_uppercase() {
        let lower = (bytes[0] as char).to_ascii_lowercase();
        name = format!("{}{}", lower, &raw[1..]);
    }
    if RESERVED_NAMES.contains(&name.as_str()) {
        return None;
    }
    Some(name)
}

fn field_path(value: &RValue) -> Option<String> {
    match value {
        RValue::Global(global) => std::str::from_utf8(&global.0).ok().map(|s| s.to_string()),
        RValue::Index(index) => {
            let left = field_path(&index.left)?;
            if let RValue::Literal(Literal::String(field)) = &*index.right {
                let field = std::str::from_utf8(field).ok()?;
                Some(format!("{}.{}", left, field))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn callee_hint(value: &RValue) -> Option<String> {
    let path = field_path(value)?;
    let last = path.rsplit('.').next()?;
    sanitize_hint(last)
}

fn rvalue_hint(value: &RValue) -> Option<String> {
    match value {
        RValue::Index(index) => {
            if field_path(value).is_some_and(|path| path.starts_with("Enum.")) {
                None
            } else {
                match &*index.right {
                    RValue::Literal(Literal::String(field)) => {
                        std::str::from_utf8(field).ok().and_then(sanitize_hint)
                    }
                    _ => None,
                }
            }
        }
        RValue::Call(call) => callee_hint(&call.value)
            .filter(|hint| hint != "new" && hint != "from"),
        RValue::MethodCall(method_call) => sanitize_hint(&method_call.method),
        RValue::Closure(closure) => closure
            .function
            .lock()
            .name
            .as_deref()
            .and_then(sanitize_hint),
        RValue::Literal(literal) => match literal {
            Literal::Number(_) | Literal::Integer(_) => Some("num".to_string()),
            Literal::String(_) => Some("text".to_string()),
            Literal::Boolean(_) => Some("flag".to_string()),
            Literal::Vector(..) => Some("vec".to_string()),
            Literal::Nil => None,
        },
        RValue::Table(_) => Some("tbl".to_string()),
        RValue::Unary(unary) if matches!(unary.operation, UnaryOperation::Length) => {
            Some("len".to_string())
        }
        RValue::Binary(binary) if matches!(binary.operation, BinaryOperation::Concat) => {
            Some("text".to_string())
        }
        _ => None,
    }
}

fn param_index(params: &[RcLocal], local: &RcLocal) -> Option<usize> {
    params.iter().position(|p| p == local)
}

fn note_param_hint(hints: &mut [Option<String>], params: &[RcLocal], local: &RcLocal, hint: &str) {
    if let Some(i) = param_index(params, local) {
        if hints[i].is_none() {
            hints[i] = Some(hint.to_string());
        }
    }
}

fn infer_param_hints(body: &mut Block, params: &[RcLocal]) -> Vec<Option<String>> {
    let mut hints = vec![None; params.len()];
    let mut visit = |statement: &mut Statement| {
        statement.post_traverse_values(&mut |value| -> Option<()> {
            if let Either::Right(rv) = value {
            match rv {
                RValue::MethodCall(method_call) => {
                    if let RValue::Local(local) = &*method_call.value {
                        let method = method_call.method.as_str();
                        let string_method = matches!(
                            method,
                            "lower"
                                | "upper"
                                | "sub"
                                | "find"
                                | "match"
                                | "gmatch"
                                | "gsub"
                                | "byte"
                                | "len"
                                | "rep"
                                | "reverse"
                        );
                        if string_method {
                            note_param_hint(&mut hints, params, local, "text");
                        } else {
                            note_param_hint(&mut hints, params, local, "obj");
                        }
                    }
                }
                RValue::Index(index) => {
                    if let RValue::Local(local) = &*index.left {
                        note_param_hint(&mut hints, params, local, "obj");
                    }
                }
                RValue::Unary(unary) => {
                    if matches!(unary.operation, UnaryOperation::Length) {
                        if let RValue::Local(local) = &*unary.value {
                            note_param_hint(&mut hints, params, local, "obj");
                        }
                    }
                }
                RValue::Binary(binary) => {
                    let is_num = matches!(
                        binary.operation,
                        BinaryOperation::Add
                            | BinaryOperation::Sub
                            | BinaryOperation::Mul
                            | BinaryOperation::Div
                            | BinaryOperation::Mod
                            | BinaryOperation::Pow
                            | BinaryOperation::IDiv
                    );
                    if is_num {
                        if let RValue::Local(local) = &*binary.left {
                            if !matches!(&*binary.right, RValue::Local(_)) {
                                note_param_hint(&mut hints, params, local, "num");
                            }
                        }
                        if let RValue::Local(local) = &*binary.right {
                            if !matches!(&*binary.left, RValue::Local(_)) {
                                note_param_hint(&mut hints, params, local, "num");
                            }
                        }
                    } else if matches!(binary.operation, BinaryOperation::Concat) {
                        if let RValue::Local(local) = &*binary.left {
                            note_param_hint(&mut hints, params, local, "text");
                        }
                        if let RValue::Local(local) = &*binary.right {
                            note_param_hint(&mut hints, params, local, "text");
                        }
                    } else if binary.operation.is_comparator() {
                        let other_hint = |other: &RValue| -> Option<&'static str> {
                            match other {
                                RValue::Literal(Literal::Number(_) | Literal::Integer(_)) => {
                                    Some("num")
                                }
                                RValue::Literal(Literal::String(_)) => Some("text"),
                                _ => None,
                            }
                        };
                        if let RValue::Local(local) = &*binary.left {
                            if let Some(h) = other_hint(&binary.right) {
                                note_param_hint(&mut hints, params, local, h);
                            }
                        }
                        if let RValue::Local(local) = &*binary.right {
                            if let Some(h) = other_hint(&binary.left) {
                                note_param_hint(&mut hints, params, local, h);
                            }
                        }
                    }
                }
                RValue::Call(call) => {
                    if let Some(path) = field_path(&call.value) {
                        let is_math = path.starts_with("math.")
                            && !matches!(
                                path.as_str(),
                                "math.random" | "math.randomseed" | "math.noise"
                            );
                        let is_ctor = matches!(
                            path.as_str(),
                            "Vector2.new"
                                | "Vector3.new"
                                | "Vector2int16.new"
                                | "Vector3int16.new"
                                | "UDim.new"
                                | "UDim2.new"
                                | "Color3.new"
                        );
                        let first_arg_text = matches!(
                            path.as_str(),
                            "string.lower"
                                | "string.upper"
                                | "string.len"
                                | "string.sub"
                                | "string.find"
                                | "string.match"
                                | "string.gmatch"
                                | "string.gsub"
                                | "string.byte"
                                | "string.rep"
                                | "string.reverse"
                                | "string.format"
                        );
                        if first_arg_text {
                            if let Some(RValue::Local(local)) = call.arguments.first() {
                                note_param_hint(&mut hints, params, local, "text");
                            }
                        } else if is_math || is_ctor {
                            for arg in &call.arguments {
                                if let RValue::Local(local) = arg {
                                    note_param_hint(&mut hints, params, local, "num");
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
            }
            None
        });
    };
    for statement in &mut body.0 {
        visit(statement);
    }
    hints
}

impl Namer {
    fn name_local(&mut self, prefix: &str, local: &RcLocal) {
        let mut lock = local.0 .0.lock();
        if self.rename || lock.0.is_none() {
            // TODO: hacky and slow
            if Arc::count(&local.0 .0) == 1 {
                lock.0 = Some("_".to_string());
            } else {
                let prefix = prefix.to_string()
                    + if self.upvalues.contains(local) {
                        "_u_"
                    } else {
                        ""
                    };
                lock.0 = Some(format!("{}{}", prefix, self.counter));
                self.counter += 1;
            }
        }
    }

    fn name_local_smart(&mut self, hint: Option<String>, fallback: &str, local: &RcLocal) {
        let mut lock = local.0 .0.lock();
        if lock.0.is_some() {
            return;
        }
        if Arc::count(&local.0 .0) == 1 {
            lock.0 = Some("_".to_string());
            return;
        }
        if let Some(base) = hint.filter(|h| !h.is_empty()) {
            if !self.used_names.contains(&base) {
                self.used_names.insert(base.clone());
                lock.0 = Some(base);
                return;
            }
            let mut n = self.counter;
            loop {
                let candidate = format!("{}{}", base, n);
                n += 1;
                if !self.used_names.contains(&candidate) {
                    self.counter = n;
                    self.used_names.insert(candidate.clone());
                    lock.0 = Some(candidate);
                    return;
                }
            }
        }
        let mut n = self.counter;
        loop {
            let candidate = format!("{}{}", fallback, n);
            n += 1;
            if !self.used_names.contains(&candidate) {
                self.counter = n;
                self.used_names.insert(candidate.clone());
                lock.0 = Some(candidate);
                return;
            }
        }
    }

    fn smart_hint(&self, local: &RcLocal, syntax: Option<String>) -> Option<String> {
        let type_hint = self.type_hints.get(local).cloned();
        match syntax {
            Some(hint)
                if !matches!(hint.as_str(), "obj" | "arg" | "value" | "num" | "text" | "flag"
                    | "tbl" | "fn" | "new" | "from") =>
            {
                Some(hint)
            }
            Some(hint) => type_hint.or(Some(hint)),
            None => type_hint,
        }
    }

    fn name_locals_smart(&mut self, block: &mut Block) {
        for statement in &mut block.0 {
            statement.post_traverse_values(&mut |value| -> Option<()> {
                if let Either::Right(RValue::Closure(closure)) = value {
                    let mut function = closure.function.lock();
                    let params = function.parameters.clone();
                    let hints = infer_param_hints(&mut function.body, &params);
                    for (i, param) in params.iter().enumerate() {
                        let combined = self.smart_hint(param, hints[i].clone());
                        self.name_local_smart(combined, "arg", param);
                    }
                    self.name_locals_smart(&mut function.body);
                }
                None
            });
            match statement {
                Statement::Assign(assign) if assign.prefix => {
                    for (i, lvalue) in assign.left.iter().enumerate() {
                        let hint = if assign.left.len() == 1 && assign.right.len() == 1 {
                            rvalue_hint(&assign.right[0])
                        } else {
                            assign.right.get(i).and_then(rvalue_hint)
                        };
                        let local = lvalue.as_local().unwrap();
                        let combined = self.smart_hint(local, hint);
                        self.name_local_smart(combined, "value", local);
                    }
                }
                Statement::If(r#if) => {
                    self.name_locals_smart(&mut r#if.then_block.lock());
                    self.name_locals_smart(&mut r#if.else_block.lock());
                }
                Statement::While(r#while) => {
                    self.name_locals_smart(&mut r#while.block.lock());
                }
                Statement::Repeat(repeat) => {
                    self.name_locals_smart(&mut repeat.block.lock());
                }
                Statement::NumericFor(numeric_for) => {
                    let combined = self.smart_hint(&numeric_for.counter, Some("index".to_string()));
                    self.name_local_smart(combined, "index", &numeric_for.counter);
                    self.name_locals_smart(&mut numeric_for.block.lock());
                }
                Statement::GenericFor(generic_for) => {
                    for res_local in &generic_for.res_locals {
                        let combined = self.smart_hint(res_local, Some("item".to_string()));
                        self.name_local_smart(combined, "item", res_local);
                    }
                    self.name_locals_smart(&mut generic_for.block.lock());
                }
                Statement::Class(class) => {
                    let hint = sanitize_hint(&class.name).or_else(|| Some("class".to_string()));
                    let combined = self.smart_hint(&class.local, hint);
                    self.name_local_smart(combined, "class", &class.local);
                }
                _ => {}
            }
        }
    }

    fn name_locals(&mut self, block: &mut Block) {
        for statement in &mut block.0 {
            // TODO: traverse_rvalues
            statement.post_traverse_values(&mut |value| -> Option<()> {
                if let itertools::Either::Right(RValue::Closure(closure)) = value {
                    let mut function = closure.function.lock();
                    for param in &function.parameters {
                        self.name_local("p", param);
                    }
                    self.name_locals(&mut function.body);
                };
                None
            });
            match statement {
                Statement::Assign(assign) if assign.prefix => {
                    for lvalue in &assign.left {
                        self.name_local("v", lvalue.as_local().unwrap());
                    }
                }
                Statement::If(r#if) => {
                    self.name_locals(&mut r#if.then_block.lock());
                    self.name_locals(&mut r#if.else_block.lock());
                }
                Statement::While(r#while) => {
                    self.name_locals(&mut r#while.block.lock());
                }
                Statement::Repeat(repeat) => {
                    self.name_locals(&mut repeat.block.lock());
                }
                Statement::NumericFor(numeric_for) => {
                    self.name_local("v", &numeric_for.counter);
                    self.name_locals(&mut numeric_for.block.lock());
                }
                Statement::GenericFor(generic_for) => {
                    for res_local in &generic_for.res_locals {
                        self.name_local("v", res_local);
                    }
                    self.name_locals(&mut generic_for.block.lock());
                }
                Statement::Class(class) => {
                    let usable = !class.name.is_empty()
                        && class.name.bytes().next().is_some_and(|b| {
                            b.is_ascii_alphabetic() || b == b'_'
                        })
                        && class.name.bytes().all(|b| {
                            b.is_ascii_alphanumeric() || b == b'_'
                        });
                    if usable {
                        class.local.0 .0.lock().0 = Some(class.name.clone());
                    } else {
                        self.name_local("v", &class.local);
                    }
                }
                _ => {}
            }
        }
    }

    // TODO: does this need to be mut?
    fn find_upvalues(&mut self, block: &mut Block) {
        for statement in &mut block.0 {
            // TODO: traverse_values
            // TODO: doesnt need to be mut
            statement.post_traverse_values(&mut |value| -> Option<()> {
                if let itertools::Either::Right(RValue::Closure(closure)) = value {
                    self.upvalues.extend(
                        closure
                            .upvalues
                            .iter()
                            .map(|u| match u {
                                Upvalue::Copy(l) | Upvalue::Ref(l) => l,
                            })
                            .cloned(),
                    );
                    self.find_upvalues(&mut closure.function.lock().body);
                };
                None
            });
            match statement {
                Statement::If(r#if) => {
                    self.find_upvalues(&mut r#if.then_block.lock());
                    self.find_upvalues(&mut r#if.else_block.lock());
                }
                Statement::While(r#while) => {
                    self.find_upvalues(&mut r#while.block.lock());
                }
                Statement::Repeat(repeat) => {
                    self.find_upvalues(&mut repeat.block.lock());
                }
                Statement::NumericFor(numeric_for) => {
                    self.find_upvalues(&mut numeric_for.block.lock());
                }
                Statement::GenericFor(generic_for) => {
                    self.find_upvalues(&mut generic_for.block.lock());
                }
                _ => {}
            }
        }
    }
}

pub fn name_locals(block: &mut Block, rename: bool) {
    let mut namer = Namer {
        rename,
        counter: 1,
        upvalues: FxHashSet::default(),
        used_names: FxHashSet::default(),
        type_hints: FxHashMap::default(),
    };
    namer.find_upvalues(block);
    namer.name_locals(block);
}

pub fn name_locals_with_hints(
    block: &mut Block,
    type_hints: FxHashMap<RcLocal, String>,
) {
    let mut namer = Namer {
        rename: true,
        counter: 1,
        upvalues: FxHashSet::default(),
        used_names: FxHashSet::default(),
        type_hints,
    };
    namer.find_upvalues(block);
    namer.name_locals_smart(block);
}
