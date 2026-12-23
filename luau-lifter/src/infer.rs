use ast::{
    BinaryOperation, Block, Call, LValue, Literal, MethodCall, RValue, RcLocal, Select, Statement,
    Traverse, UnaryOperation,
};
use by_address::ByAddress;
use parking_lot::Mutex;
use rustc_hash::FxHashMap;
use triomphe::Arc;

type FuncKey = ByAddress<Arc<Mutex<ast::Function>>>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum InferType {
    Number,
    String,
    Boolean,
    Vector2,
    Vector3,
    Color3,
    UDim,
    UDim2,
    CFrame,
    Ray,
    Instance,
    EnumItem,
    Table,
    Function,
}

impl InferType {
    fn annotation(self) -> &'static str {
        match self {
            InferType::Number => "number",
            InferType::String => "string",
            InferType::Boolean => "boolean",
            InferType::Vector2 => "Vector2",
            InferType::Vector3 => "Vector3",
            InferType::Color3 => "Color3",
            InferType::UDim => "UDim",
            InferType::UDim2 => "UDim2",
            InferType::CFrame => "CFrame",
            InferType::Ray => "Ray",
            InferType::Instance => "Instance",
            InferType::EnumItem => "EnumItem",
            InferType::Table => "table",
            InferType::Function => "(...any) -> any",
        }
    }

    fn hint(self) -> &'static str {
        match self {
            InferType::Number => "num",
            InferType::String => "text",
            InferType::Boolean => "flag",
            InferType::Vector2 => "vector2",
            InferType::Vector3 => "vector3",
            InferType::Color3 => "color",
            InferType::UDim => "udim",
            InferType::UDim2 => "udim2",
            InferType::CFrame => "cframe",
            InferType::Ray => "ray",
            InferType::Instance => "instance",
            InferType::EnumItem => "enumItem",
            InferType::Table => "tbl",
            InferType::Function => "fn",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TypeState {
    Unknown,
    Known(InferType),
    Conflict,
}

fn merge_states(a: TypeState, b: TypeState) -> TypeState {
    match (a, b) {
        (TypeState::Unknown, other) | (other, TypeState::Unknown) => other,
        (TypeState::Conflict, _) | (_, TypeState::Conflict) => TypeState::Conflict,
        (TypeState::Known(x), TypeState::Known(y)) => {
            if x == y {
                TypeState::Known(x)
            } else {
                TypeState::Conflict
            }
        }
    }
}

struct FuncInfo {
    key: FuncKey,
    params: Vec<RcLocal>,
    is_variadic: bool,
    return_type: TypeState,
}

struct Inference {
    types: FxHashMap<RcLocal, TypeState>,
    funcs: Vec<FuncInfo>,
    func_by_key: FxHashMap<FuncKey, usize>,
    local_funcs: FxHashMap<RcLocal, usize>,
    named_funcs: FxHashMap<String, usize>,
    changed: bool,
}

fn literal_type(literal: &Literal) -> InferType {
    match literal {
        Literal::Nil => InferType::Table, // never used as a concrete annotation
        Literal::Boolean(_) => InferType::Boolean,
        Literal::Number(_) | Literal::Integer(_) => InferType::Number,
        Literal::String(_) => InferType::String,
        Literal::Vector(..) => InferType::Vector3,
    }
}

fn type_from_check_name(name: &str, is_typeof: bool) -> Option<InferType> {
    match name {
        "number" => Some(InferType::Number),
        "string" => Some(InferType::String),
        "boolean" => Some(InferType::Boolean),
        "table" => Some(InferType::Table),
        "function" => Some(InferType::Function),
        "Vector2" => Some(InferType::Vector2),
        "Vector3" => Some(InferType::Vector3),
        "Color3" => Some(InferType::Color3),
        "UDim" => Some(InferType::UDim),
        "UDim2" => Some(InferType::UDim2),
        "CFrame" => Some(InferType::CFrame),
        "Ray" => Some(InferType::Ray),
        "Instance" => Some(InferType::Instance),
        "EnumItem" => Some(InferType::EnumItem),
        _ if is_typeof && name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) => {
            Some(InferType::Instance)
        }
        _ => None,
    }
}

fn path_of_rvalue(value: &RValue) -> Option<String> {
    match value {
        RValue::Global(global) => std::str::from_utf8(&global.0).ok().map(str::to_string),
        RValue::Index(index) => {
            let left = path_of_rvalue(&index.left)?;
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

fn path_of_lvalue(value: &LValue) -> Option<String> {
    match value {
        LValue::Global(global) => std::str::from_utf8(&global.0).ok().map(str::to_string),
        LValue::Index(index) => {
            let left = path_of_rvalue(&index.left)?;
            if let RValue::Literal(Literal::String(field)) = &*index.right {
                let field = std::str::from_utf8(field).ok()?;
                Some(format!("{}.{}", left, field))
            } else {
                None
            }
        }
        LValue::Local(_) => None,
    }
}

fn method_string_receiver(method: &str) -> bool {
    matches!(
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
            | "split"
    )
}

fn method_instance_receiver(method: &str) -> bool {
    matches!(
        method,
        "IsA"
            | "IsDescendantOf"
            | "FindFirstChild"
            | "FindFirstChildOfClass"
            | "FindFirstChildWhichIsA"
            | "FindFirstAncestor"
            | "FindFirstAncestorOfClass"
            | "FindFirstAncestorWhichIsA"
            | "WaitForChild"
            | "GetChildren"
            | "GetDescendants"
            | "GetService"
            | "Clone"
            | "Destroy"
            | "GetAttribute"
            | "SetAttribute"
            | "GetAttributes"
            | "GetFullName"
            | "GetPivot"
            | "GetExtentsSize"
            | "GetPropertyChangedSignal"
            | "GetBoundingBox"
    )
}

fn string_method_return(method: &str) -> TypeState {
    match method {
        "lower" | "upper" | "sub" | "gsub" | "rep" | "reverse" | "format" => {
            TypeState::Known(InferType::String)
        }
        "len" | "find" | "byte" => TypeState::Known(InferType::Number),
        "split" => TypeState::Known(InferType::Table),
        _ => TypeState::Unknown,
    }
}

fn instance_method_return(method: &str) -> TypeState {
    match method {
        "FindFirstChild"
        | "FindFirstChildOfClass"
        | "FindFirstChildWhichIsA"
        | "FindFirstAncestor"
        | "FindFirstAncestorOfClass"
        | "FindFirstAncestorWhichIsA"
        | "WaitForChild"
        | "GetService"
        | "Clone" => TypeState::Known(InferType::Instance),
        "GetChildren" | "GetDescendants" | "GetAttributes" => TypeState::Known(InferType::Table),
        "IsA" | "IsDescendantOf" => TypeState::Known(InferType::Boolean),
        "GetFullName" => TypeState::Known(InferType::String),
        "GetPivot" | "GetBoundingBox" => TypeState::Known(InferType::CFrame),
        "GetExtentsSize" => TypeState::Known(InferType::Vector3),
        _ => TypeState::Unknown,
    }
}

impl Inference {
    fn new() -> Self {
        Self {
            types: FxHashMap::default(),
            funcs: Vec::new(),
            func_by_key: FxHashMap::default(),
            local_funcs: FxHashMap::default(),
            named_funcs: FxHashMap::default(),
            changed: false,
        }
    }

    fn type_of(&self, local: &RcLocal) -> TypeState {
        self.types.get(local).copied().unwrap_or(TypeState::Unknown)
    }

    fn merge_local(&mut self, local: &RcLocal, incoming: TypeState) {
        if incoming == TypeState::Unknown {
            return;
        }
        let current = self.type_of(local);
        let merged = merge_states(current, incoming);
        if merged != current {
            self.types.insert(local.clone(), merged);
            self.changed = true;
        }
    }

    fn merge_local_type(&mut self, local: &RcLocal, ty: InferType) {
        self.merge_local(local, TypeState::Known(ty));
    }

    fn constrain_local(&mut self, value: &RValue, ty: InferType) {
        if let RValue::Local(local) = value {
            self.merge_local_type(local, ty);
        }
    }

    fn collect_block(&mut self, block: &Block) {
        for statement in &block.0 {
            match statement {
                Statement::Assign(assign) => {
                    for (lvalue, rvalue) in assign.left.iter().zip(assign.right.iter()) {
                        if let RValue::Closure(closure) = rvalue {
                            self.collect_rvalue(rvalue);
                            if let Some(&id) = self.func_by_key.get(&closure.function) {
                                match lvalue {
                                    LValue::Local(local) => {
                                        self.local_funcs.insert(local.clone(), id);
                                    }
                                    LValue::Global(_) | LValue::Index(_) => {
                                        if let Some(path) = path_of_lvalue(lvalue) {
                                            self.named_funcs.insert(path, id);
                                        }
                                    }
                                }
                            }
                        } else {
                            self.collect_rvalue(rvalue);
                        }
                    }
                    if assign.left.len() > assign.right.len() {
                        for rvalue in &assign.right {
                            self.collect_rvalue(rvalue);
                        }
                    }
                }
                Statement::If(r#if) => {
                    self.collect_rvalue(&r#if.condition);
                    self.collect_block(&r#if.then_block.lock());
                    self.collect_block(&r#if.else_block.lock());
                }
                Statement::While(r#while) => {
                    self.collect_rvalue(&r#while.condition);
                    self.collect_block(&r#while.block.lock());
                }
                Statement::Repeat(repeat) => {
                    self.collect_block(&repeat.block.lock());
                    self.collect_rvalue(&repeat.condition);
                }
                Statement::NumericFor(numeric_for) => {
                    self.collect_rvalue(&numeric_for.initial);
                    self.collect_rvalue(&numeric_for.limit);
                    self.collect_rvalue(&numeric_for.step);
                    self.collect_block(&numeric_for.block.lock());
                }
                Statement::GenericFor(generic_for) => {
                    for rvalue in &generic_for.right {
                        self.collect_rvalue(rvalue);
                    }
                    self.collect_block(&generic_for.block.lock());
                }
                Statement::Class(class) => {
                    for method in &class.methods {
                        self.collect_rvalue(&method.value);
                    }
                }
                _ => {
                    for rvalue in statement.rvalues() {
                        self.collect_rvalue(rvalue);
                    }
                }
            }
        }
    }

    fn collect_rvalue(&mut self, value: &RValue) {
        match value {
            RValue::Closure(closure) => {
                let key = closure.function.clone();
                if self.func_by_key.contains_key(&key) {
                    return;
                }
                let function = closure.function.lock();
                let id = self.funcs.len();
                self.funcs.push(FuncInfo {
                    key: key.clone(),
                    params: function.parameters.clone(),
                    is_variadic: function.is_variadic,
                    return_type: TypeState::Unknown,
                });
                self.func_by_key.insert(key, id);
                self.collect_block(&function.body);
            }
            RValue::Call(call) => {
                self.collect_rvalue(&call.value);
                for arg in &call.arguments {
                    self.collect_rvalue(arg);
                }
            }
            RValue::MethodCall(method_call) => {
                self.collect_rvalue(&method_call.value);
                for arg in &method_call.arguments {
                    self.collect_rvalue(arg);
                }
            }
            RValue::Table(table) => {
                for (key, val) in &table.0 {
                    if let Some(key) = key {
                        self.collect_rvalue(key);
                    }
                    self.collect_rvalue(val);
                }
            }
            RValue::Index(index) => {
                self.collect_rvalue(&index.left);
                self.collect_rvalue(&index.right);
            }
            RValue::Unary(unary) => self.collect_rvalue(&unary.value),
            RValue::Binary(binary) => {
                self.collect_rvalue(&binary.left);
                self.collect_rvalue(&binary.right);
            }
            RValue::Select(Select::Call(call)) => {
                self.collect_rvalue(&call.value);
                for arg in &call.arguments {
                    self.collect_rvalue(arg);
                }
            }
            RValue::Select(Select::MethodCall(method_call)) => {
                self.collect_rvalue(&method_call.value);
                for arg in &method_call.arguments {
                    self.collect_rvalue(arg);
                }
            }
            _ => {}
        }
    }

    fn apply_type_guards(&mut self, condition: &RValue) {
        match condition {
            RValue::Binary(binary) if binary.operation == BinaryOperation::And => {
                self.apply_type_guards(&binary.left);
                self.apply_type_guards(&binary.right);
            }
            RValue::Binary(binary) if binary.operation == BinaryOperation::Equal => {
                let mut handled = false;
                for (call_side, literal_side) in
                    [(&binary.left, &binary.right), (&binary.right, &binary.left)]
                {
                    if let RValue::Literal(Literal::String(name_bytes)) = &**literal_side {
                        if let RValue::Call(call) = &**call_side {
                            if let Some(path) = path_of_rvalue(&call.value) {
                                if (path == "type" || path == "typeof" || path == "typeof")
                                    && call.arguments.len() == 1
                                {
                                    if let RValue::Local(local) = &call.arguments[0] {
                                        if let Ok(name) = std::str::from_utf8(name_bytes) {
                                            if let Some(ty) =
                                                type_from_check_name(name, path == "typeof")
                                            {
                                                self.merge_local_type(local, ty);
                                                handled = true;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if !handled {
                    for (value_side, other_side) in
                        [(&binary.left, &binary.right), (&binary.right, &binary.left)]
                    {
                        if let RValue::Local(local) = &**value_side {
                            if let Some(path) = path_of_rvalue(other_side) {
                                if path.starts_with("Enum.") {
                                    self.merge_local_type(local, InferType::EnumItem);
                                }
                            } else if let RValue::Literal(Literal::Number(_) | Literal::Integer(_)) =
                                &**other_side
                            {
                                // Equality against numbers is weak evidence; do not infer.
                            }
                        }
                    }
                }
            }
            RValue::MethodCall(method_call) => {
                if method_call.method == "IsA" {
                    if let RValue::Local(local) = &*method_call.value {
                        self.merge_local_type(local, InferType::Instance);
                    }
                }
            }
            _ => {}
        }
    }

    fn infer_block(&mut self, block: &Block, current: Option<usize>) {
        for statement in &block.0 {
            match statement {
                Statement::Assign(assign) => {
                    for lvalue in &assign.left {
                        if let LValue::Index(index) = lvalue {
                            self.infer_rvalue(&index.left, current);
                            self.infer_rvalue(&index.right, current);
                        }
                    }
                    let mut right_types = Vec::with_capacity(assign.right.len());
                    for rvalue in &assign.right {
                        right_types.push(self.infer_rvalue(rvalue, current));
                    }
                    if assign.left.len() == assign.right.len() {
                        for (lvalue, ty) in assign.left.iter().zip(right_types) {
                            if let LValue::Local(local) = lvalue {
                                self.merge_local(local, ty);
                            }
                        }
                    }
                }
                Statement::Return(ret) => {
                    let mut types = Vec::with_capacity(ret.values.len());
                    for rvalue in &ret.values {
                        types.push(self.infer_rvalue(rvalue, current));
                    }
                    if let Some(id) = current {
                        if types.len() == 1 {
                            let incoming = types[0];
                            if incoming != TypeState::Unknown {
                                let merged = merge_states(self.funcs[id].return_type, incoming);
                                if merged != self.funcs[id].return_type {
                                    self.funcs[id].return_type = merged;
                                    self.changed = true;
                                }
                            }
                        }
                    }
                }
                Statement::If(r#if) => {
                    self.apply_type_guards(&r#if.condition);
                    self.infer_rvalue(&r#if.condition, current);
                    self.infer_block(&r#if.then_block.lock(), current);
                    self.infer_block(&r#if.else_block.lock(), current);
                }
                Statement::While(r#while) => {
                    self.apply_type_guards(&r#while.condition);
                    self.infer_rvalue(&r#while.condition, current);
                    self.infer_block(&r#while.block.lock(), current);
                }
                Statement::Repeat(repeat) => {
                    self.infer_block(&repeat.block.lock(), current);
                    self.apply_type_guards(&repeat.condition);
                    self.infer_rvalue(&repeat.condition, current);
                }
                Statement::NumericFor(numeric_for) => {
                    self.infer_rvalue(&numeric_for.initial, current);
                    self.infer_rvalue(&numeric_for.limit, current);
                    self.infer_rvalue(&numeric_for.step, current);
                    self.merge_local_type(&numeric_for.counter, InferType::Number);
                    self.infer_block(&numeric_for.block.lock(), current);
                }
                Statement::GenericFor(generic_for) => {
                    for rvalue in &generic_for.right {
                        let ty = self.infer_rvalue(rvalue, current);
                        if let Some(InferType::Table) = match ty {
                            TypeState::Known(t) => Some(t),
                            _ => None,
                        } {
                            // Expected iterable table; no extra bound locals inferred.
                        }
                    }
                    self.infer_block(&generic_for.block.lock(), current);
                }
                Statement::Call(call) => {
                    self.infer_call(call, current);
                }
                Statement::MethodCall(method_call) => {
                    self.infer_method_call(method_call, current);
                }
                Statement::Class(class) => {
                    for method in &class.methods {
                        self.infer_rvalue(&method.value, current);
                    }
                }
                _ => {
                    for rvalue in statement.rvalues() {
                        self.infer_rvalue(rvalue, current);
                    }
                }
            }
        }
    }

    fn infer_binary(&mut self, binary: &ast::Binary, current: Option<usize>) -> TypeState {
        let left = self.infer_rvalue(&binary.left, current);
        let right = self.infer_rvalue(&binary.right, current);
        let lk = match left {
            TypeState::Known(t) => Some(t),
            _ => None,
        };
        let rk = match right {
            TypeState::Known(t) => Some(t),
            _ => None,
        };
        let is_vector = |t: InferType| matches!(t, InferType::Vector2 | InferType::Vector3);
        match binary.operation {
            BinaryOperation::Add | BinaryOperation::Sub => {
                if let Some(t) = lk.filter(|t| is_vector(*t)) {
                    self.constrain_local(&binary.right, t);
                    return TypeState::Known(t);
                }
                if let Some(t) = rk.filter(|t| is_vector(*t)) {
                    self.constrain_local(&binary.left, t);
                    return TypeState::Known(t);
                }
                if lk == Some(InferType::Number) || rk == Some(InferType::Number) {
                    self.constrain_local(&binary.left, InferType::Number);
                    self.constrain_local(&binary.right, InferType::Number);
                    if matches!(left, TypeState::Conflict) || matches!(right, TypeState::Conflict) {
                        return TypeState::Unknown;
                    }
                    return TypeState::Known(InferType::Number);
                }
                TypeState::Unknown
            }
            BinaryOperation::Mul | BinaryOperation::Div => {
                if let Some(t) = lk.filter(|t| is_vector(*t)) {
                    self.constrain_local(&binary.right, InferType::Number);
                    return TypeState::Known(t);
                }
                if let Some(t) = rk.filter(|t| is_vector(*t)) {
                    self.constrain_local(&binary.left, InferType::Number);
                    return TypeState::Known(t);
                }
                if lk == Some(InferType::Number) || rk == Some(InferType::Number) {
                    self.constrain_local(&binary.left, InferType::Number);
                    self.constrain_local(&binary.right, InferType::Number);
                    return TypeState::Known(InferType::Number);
                }
                TypeState::Unknown
            }
            BinaryOperation::Mod
            | BinaryOperation::Pow
            | BinaryOperation::IDiv => {
                if lk == Some(InferType::Number) || rk == Some(InferType::Number) {
                    self.constrain_local(&binary.left, InferType::Number);
                    self.constrain_local(&binary.right, InferType::Number);
                    return TypeState::Known(InferType::Number);
                }
                TypeState::Unknown
            }
            BinaryOperation::Concat => TypeState::Known(InferType::String),
            BinaryOperation::Equal
            | BinaryOperation::NotEqual
            | BinaryOperation::LessThan
            | BinaryOperation::LessThanOrEqual
            | BinaryOperation::GreaterThan
            | BinaryOperation::GreaterThanOrEqual => {
                if matches!(
                    binary.operation,
                    BinaryOperation::LessThan
                        | BinaryOperation::LessThanOrEqual
                        | BinaryOperation::GreaterThan
                        | BinaryOperation::GreaterThanOrEqual
                ) {
                    if lk == Some(InferType::Number) || rk == Some(InferType::Number) {
                        self.constrain_local(&binary.left, InferType::Number);
                        self.constrain_local(&binary.right, InferType::Number);
                    } else if lk == Some(InferType::String) || rk == Some(InferType::String) {
                        self.constrain_local(&binary.left, InferType::String);
                        self.constrain_local(&binary.right, InferType::String);
                    }
                }
                TypeState::Known(InferType::Boolean)
            }
            BinaryOperation::And | BinaryOperation::Or => {
                if lk == Some(InferType::Boolean) && rk == Some(InferType::Boolean) {
                    TypeState::Known(InferType::Boolean)
                } else {
                    TypeState::Unknown
                }
            }
        }
    }

    fn infer_method_call(&mut self, call: &MethodCall, current: Option<usize>) -> TypeState {
        let receiver = self.infer_rvalue(&call.value, current);
        for arg in &call.arguments {
            self.infer_rvalue(arg, current);
        }
        let method = call.method.as_str();
        if method == "format" {
            if let RValue::Literal(Literal::String(_)) = &*call.value {
                return TypeState::Known(InferType::String);
            }
        }
        if method_string_receiver(method) {
            self.constrain_local(&call.value, InferType::String);
            return string_method_return(method);
        }
        if method_instance_receiver(method) {
            self.constrain_local(&call.value, InferType::Instance);
            return instance_method_return(method);
        }
        if let TypeState::Known(recv_ty) = receiver {
            match recv_ty {
                InferType::Vector3 => match method {
                    "Dot" | "Angle" => return TypeState::Known(InferType::Number),
                    "Cross" | "Lerp" | "Max" | "Min" | "Abs" => {
                        return TypeState::Known(InferType::Vector3)
                    }
                    _ => {}
                },
                InferType::Vector2 => match method {
                    "Dot" => return TypeState::Known(InferType::Number),
                    "Lerp" | "Max" | "Min" | "Abs" => {
                        return TypeState::Known(InferType::Vector2)
                    }
                    _ => {}
                },
                InferType::Color3 => {
                    if method == "Lerp" {
                        return TypeState::Known(InferType::Color3);
                    }
                }
                InferType::CFrame => match method {
                    "Lerp" | "ToWorldSpace" | "ToObjectSpace" | "Inverse" | "Orthonormalize"
                    | "ToOrientation" => return TypeState::Known(InferType::CFrame),
                    _ => {}
                },
                InferType::EnumItem => {
                    if method == "GetEnumItems" {
                        return TypeState::Known(InferType::Table);
                    }
                }
                _ => {}
            }
        }
        if method == "Lerp" {
            // Ambiguous receiver: only infer when receiver type was already known.
            return match receiver {
                TypeState::Known(InferType::Vector3) => TypeState::Known(InferType::Vector3),
                TypeState::Known(InferType::Vector2) => TypeState::Known(InferType::Vector2),
                TypeState::Known(InferType::Color3) => TypeState::Known(InferType::Color3),
                TypeState::Known(InferType::CFrame) => TypeState::Known(InferType::CFrame),
                _ => TypeState::Unknown,
            };
        }
        TypeState::Unknown
    }

    fn builtin_call(&mut self, path: &str, call: &Call, arg_types: &[TypeState]) -> TypeState {
        let constrain_arg = |this: &mut Self, index: usize, ty: InferType| {
            if let Some(arg) = call.arguments.get(index) {
                this.constrain_local(arg, ty);
            }
        };
        match path {
            "Vector2.new" => {
                constrain_arg(self, 0, InferType::Number);
                constrain_arg(self, 1, InferType::Number);
                return TypeState::Known(InferType::Vector2);
            }
            "Vector3.new" => {
                for i in 0..3 {
                    constrain_arg(self, i, InferType::Number);
                }
                return TypeState::Known(InferType::Vector3);
            }
            "Color3.new" | "Color3.fromRGB" | "Color3.fromHSV" => {
                for i in 0..3 {
                    constrain_arg(self, i, InferType::Number);
                }
                return TypeState::Known(InferType::Color3);
            }
            "Color3.fromHex" => {
                constrain_arg(self, 0, InferType::String);
                return TypeState::Known(InferType::Color3);
            }
            "UDim.new" => {
                constrain_arg(self, 0, InferType::Number);
                constrain_arg(self, 1, InferType::Number);
                return TypeState::Known(InferType::UDim);
            }
            "UDim2.new" => {
                if call.arguments.len() == 4 {
                    for i in 0..4 {
                        constrain_arg(self, i, InferType::Number);
                    }
                } else if call.arguments.len() == 2 {
                    constrain_arg(self, 0, InferType::UDim);
                    constrain_arg(self, 1, InferType::UDim);
                }
                return TypeState::Known(InferType::UDim2);
            }
            "CFrame.new" => {
                match call.arguments.len() {
                    1 | 2 => {
                        for i in 0..call.arguments.len() {
                            constrain_arg(self, i, InferType::Vector3);
                        }
                    }
                    3 | 6 => {
                        for i in 0..call.arguments.len() {
                            constrain_arg(self, i, InferType::Number);
                        }
                    }
                    _ => {}
                }
                return TypeState::Known(InferType::CFrame);
            }
            "CFrame.Angles"
            | "CFrame.fromEulerAnglesXYZ"
            | "CFrame.fromEulerAnglesYXZ"
            | "CFrame.fromEulerAnglesZYX"
            | "CFrame.fromOrientation" => {
                for i in 0..call.arguments.len() {
                    constrain_arg(self, i, InferType::Number);
                }
                return TypeState::Known(InferType::CFrame);
            }
            "CFrame.lookAt" => {
                constrain_arg(self, 0, InferType::Vector3);
                constrain_arg(self, 1, InferType::Vector3);
                return TypeState::Known(InferType::CFrame);
            }
            "CFrame.fromAxisAngle" => {
                constrain_arg(self, 0, InferType::Vector3);
                constrain_arg(self, 1, InferType::Number);
                return TypeState::Known(InferType::CFrame);
            }
            "Ray.new" => {
                constrain_arg(self, 0, InferType::Vector3);
                constrain_arg(self, 1, InferType::Vector3);
                return TypeState::Known(InferType::Ray);
            }
            "Instance.new" => {
                constrain_arg(self, 0, InferType::String);
                return TypeState::Known(InferType::Instance);
            }
            "TweenInfo.new" => {
                constrain_arg(self, 0, InferType::Number);
                constrain_arg(self, 1, InferType::EnumItem);
                constrain_arg(self, 2, InferType::EnumItem);
                constrain_arg(self, 3, InferType::Number);
                constrain_arg(self, 4, InferType::Boolean);
                constrain_arg(self, 5, InferType::Number);
                return TypeState::Unknown;
            }
            "tostring" | "type" | "typeof" => return TypeState::Known(InferType::String),
            "pairs" | "ipairs" | "next" => {
                constrain_arg(self, 0, InferType::Table);
                return TypeState::Unknown;
            }
            "assert" => return arg_types.first().copied().unwrap_or(TypeState::Unknown),
            "string.len" | "string.byte" | "string.find" => {
                constrain_arg(self, 0, InferType::String);
                return TypeState::Known(InferType::Number);
            }
            "string.lower" | "string.upper" | "string.sub" | "string.rep" | "string.reverse"
            | "string.gsub" | "string.format" => {
                constrain_arg(self, 0, InferType::String);
                return TypeState::Known(InferType::String);
            }
            "string.split" => {
                constrain_arg(self, 0, InferType::String);
                return TypeState::Known(InferType::Table);
            }
            "table.concat" => {
                constrain_arg(self, 0, InferType::Table);
                return TypeState::Known(InferType::String);
            }
            "table.find" => {
                constrain_arg(self, 0, InferType::Table);
                return TypeState::Known(InferType::Number);
            }
            "table.insert" | "table.remove" | "table.sort" | "table.clear" | "table.freeze" => {
                constrain_arg(self, 0, InferType::Table);
                return TypeState::Unknown;
            }
            "table.clone" | "table.create" | "table.pack" | "table.move" => {
                constrain_arg(self, 0, InferType::Table);
                return TypeState::Known(InferType::Table);
            }
            _ => {}
        }
        if path.starts_with("math.") {
            for i in 0..call.arguments.len() {
                constrain_arg(self, i, InferType::Number);
            }
            if path == "math.randomseed" {
                return TypeState::Unknown;
            }
            return TypeState::Known(InferType::Number);
        }
        TypeState::Unknown
    }

    fn infer_call(&mut self, call: &Call, current: Option<usize>) -> TypeState {
        let path = path_of_rvalue(&call.value);
        let target = match &*call.value {
            RValue::Local(local) => self.local_funcs.get(local).copied(),
            RValue::Closure(closure) => self.func_by_key.get(&closure.function).copied(),
            _ => path
                .as_deref()
                .and_then(|path| self.named_funcs.get(path).copied()),
        };
        if matches!(&*call.value, RValue::Closure(_)) {
            self.infer_rvalue(&call.value, current);
        }
        let mut arg_types = Vec::with_capacity(call.arguments.len());
        for arg in &call.arguments {
            arg_types.push(self.infer_rvalue(arg, current));
        }
        if let Some(id) = target {
            let info = &self.funcs[id];
            let params = info.params.clone();
            let return_type = info.return_type;
            let is_variadic = info.is_variadic;
            let count = if is_variadic {
                params.len()
            } else {
                params.len()
            };
            for i in 0..count.min(arg_types.len()) {
                if arg_types[i] != TypeState::Unknown && arg_types[i] != TypeState::Conflict {
                    self.merge_local(&params[i], arg_types[i]);
                }
            }
            return return_type;
        }
        if let Some(path) = path {
            let result = self.builtin_call(&path, call, &arg_types);
            if result != TypeState::Unknown {
                return result;
            }
            if path.starts_with("Enum.") {
                return TypeState::Known(InferType::EnumItem);
            }
        } else {
            if let RValue::Local(_) = &*call.value {
                self.constrain_local(&call.value, InferType::Function);
            } else {
                self.infer_rvalue(&call.value, current);
            }
        }
        TypeState::Unknown
    }

    fn infer_rvalue(&mut self, value: &RValue, current: Option<usize>) -> TypeState {
        match value {
            RValue::Local(local) => self.type_of(local),
            RValue::Literal(literal) => match literal {
                Literal::Nil => TypeState::Unknown,
                other => TypeState::Known(literal_type(other)),
            },
            RValue::Table(table) => {
                for (key, val) in &table.0 {
                    if let Some(key) = key {
                        self.infer_rvalue(key, current);
                    }
                    self.infer_rvalue(val, current);
                }
                TypeState::Known(InferType::Table)
            }
            RValue::Closure(closure) => {
                if let Some(&id) = self.func_by_key.get(&closure.function) {
                    let function = closure.function.lock();
                    self.infer_block(&function.body, Some(id));
                }
                TypeState::Known(InferType::Function)
            }
            RValue::Index(index) => {
                let left = self.infer_rvalue(&index.left, current);
                if let Some(path) = path_of_rvalue(value) {
                    if path.starts_with("Enum.") {
                        return TypeState::Known(InferType::EnumItem);
                    }
                }
                let field = match &*index.right {
                    RValue::Literal(Literal::String(bytes)) => std::str::from_utf8(bytes).ok(),
                    _ => None,
                };
                if let Some(field) = field {
                    if let TypeState::Known(ty) = left {
                        match (ty, field) {
                            (InferType::Vector3, "X" | "Y" | "Z" | "Magnitude") => {
                                return TypeState::Known(InferType::Number)
                            }
                            (InferType::Vector2, "X" | "Y" | "Magnitude") => {
                                return TypeState::Known(InferType::Number)
                            }
                            (InferType::Vector3, "Unit") => {
                                return TypeState::Known(InferType::Vector3)
                            }
                            (InferType::Vector2, "Unit") => {
                                return TypeState::Known(InferType::Vector2)
                            }
                            (InferType::Color3, "R" | "G" | "B") => {
                                return TypeState::Known(InferType::Number)
                            }
                            (InferType::UDim, "Scale" | "Offset") => {
                                return TypeState::Known(InferType::Number)
                            }
                            (InferType::UDim2, "X" | "Y" | "Width" | "Height") => {
                                return TypeState::Known(InferType::UDim)
                            }
                            (InferType::Ray, "Origin" | "Direction") => {
                                return TypeState::Known(InferType::Vector3)
                            }
                            (InferType::EnumItem, "Name") => {
                                return TypeState::Known(InferType::String)
                            }
                            (InferType::EnumItem, "Value") => {
                                return TypeState::Known(InferType::Number)
                            }
                            (InferType::CFrame, "Position" | "LookVector" | "RightVector" | "UpVector") => {
                                return TypeState::Known(InferType::Vector3)
                            }
                            (InferType::CFrame, "X" | "Y" | "Z") => {
                                return TypeState::Known(InferType::Number)
                            }
                            (InferType::Instance, "Name" | "ClassName" | "FullName") => {
                                return TypeState::Known(InferType::String)
                            }
                            (InferType::Instance, "Parent") => {
                                return TypeState::Known(InferType::Instance)
                            }
                            (
                                InferType::Instance,
                                "Position" | "Size" | "Velocity" | "AssemblyLinearVelocity"
                                | "AssemblyAngularVelocity",
                            ) => return TypeState::Known(InferType::Vector3),
                            (InferType::Instance, "CFrame" | "Transform") => {
                                return TypeState::Known(InferType::CFrame)
                            }
                            (InferType::Instance, "Color" | "Color3") => {
                                return TypeState::Known(InferType::Color3)
                            }
                            (
                                InferType::Instance,
                                "Transparency" | "Rotation" | "Health" | "WalkSpeed"
                                | "JumpPower" | "MaxHealth",
                            ) => return TypeState::Known(InferType::Number),
                            (
                                InferType::Instance,
                                "CanCollide" | "Anchored" | "Enabled" | "Visible" | "Archivable",
                            ) => return TypeState::Known(InferType::Boolean),
                            _ => {}
                        }
                    }
                }
                TypeState::Unknown
            }
            RValue::Call(call) => self.infer_call(call, current),
            RValue::MethodCall(method_call) => self.infer_method_call(method_call, current),
            RValue::Unary(unary) => {
                let inner = self.infer_rvalue(&unary.value, current);
                match unary.operation {
                    UnaryOperation::Not => TypeState::Known(InferType::Boolean),
                    UnaryOperation::Negate => {
                        self.constrain_local(&unary.value, InferType::Number);
                        TypeState::Known(InferType::Number)
                    }
                    UnaryOperation::Length => {
                        let _ = inner;
                        TypeState::Known(InferType::Number)
                    }
                }
            }
            RValue::Binary(binary) => self.infer_binary(binary, current),
            RValue::Select(Select::Call(call)) => self.infer_call(call, current),
            RValue::Select(Select::MethodCall(method_call)) => {
                self.infer_method_call(method_call, current)
            }
            _ => TypeState::Unknown,
        }
    }

    fn finalize(&mut self, block: &Block, emit_parameter_types: bool) -> FxHashMap<RcLocal, String> {
        self.collect_block(block);
        for _ in 0..12 {
            self.changed = false;
            self.infer_block(block, None);
            if !self.changed {
                break;
            }
        }
        let mut hints = FxHashMap::default();
        for (local, state) in &self.types {
            if let TypeState::Known(ty) = state {
                hints.insert(local.clone(), ty.hint().to_string());
            }
        }
        if emit_parameter_types {
            for func in &self.funcs {
                let mut function = func.key.0.lock();
                function.parameter_types = func
                    .params
                    .iter()
                    .map(|param| match self.types.get(param) {
                        Some(TypeState::Known(ty)) => Some(ty.annotation().to_string()),
                        _ => None,
                    })
                    .collect();
            }
        } else {
            for func in &self.funcs {
                func.key.0.lock().parameter_types.clear();
            }
        }
        hints
    }
}

pub fn infer_types(block: &Block, emit_parameter_types: bool) -> FxHashMap<RcLocal, String> {
    let mut inference = Inference::new();
    inference.finalize(block, emit_parameter_types)
}
