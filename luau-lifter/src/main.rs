use luau_lifter::{decompile_bytecode_with_options, DecompileOptions};

fn usage() -> ! {
    eprintln!(
        "usage: sunc_lifter <file> [-e] [--key N] [--no-inline] [--no-smart-names] [--no-recover-calls] [--metadata-line] [--no-type-inference] [--no-emit-parameter-types]"
    );
    std::process::exit(2);
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || args[0].starts_with('-') {
        usage();
    }
    let file_name = &args[0];
    let mut key: u8 = 1;
    let mut options = DecompileOptions::default();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "-e" => key = 203,
            "--key" => {
                i += 1;
                if i >= args.len() {
                    usage();
                }
                key = args[i].parse().unwrap_or_else(|_| usage());
            }
            "--no-inline" => options.inliner = false,
            "--no-smart-names" => options.smart_variable_renamer = false,
            "--no-recover-calls" => options.recover_inlined_calls = false,
            "--metadata-line" => options.include_line_metadata = true,
            "--no-type-inference" => options.type_inference = false,
            "--no-emit-parameter-types" => options.emit_parameter_types = false,
            _ => usage(),
        }
        i += 1;
    }
    let bytecode = std::fs::read(file_name).expect("failed to read file");
    println!(
        "{}",
        decompile_bytecode_with_options(&bytecode, key, &options)
    );
}
