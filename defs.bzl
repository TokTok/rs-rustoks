"""Runs rs-rustoks on Rust targets, like rules_rust runs clippy."""

load("@rules_shell//shell:sh_test.bzl", "sh_test")
load("@rules_rust//rust:defs.bzl", "rust_clippy_action", "rust_common")

RsTokstyleInfo = provider(
    doc = "What the functions of a crate and its dependencies do, for the crates that call them.",
    fields = {"summaries": "depset of summary files"},
)

def _impl(target, ctx, capture):
    deps = [
        dep[RsTokstyleInfo].summaries
        for dep in getattr(ctx.rule.attr, "deps", [])
        if RsTokstyleInfo in dep
    ]
    summaries = depset(transitive = deps)
    crate_info = rust_clippy_action.get_clippy_ready_crate_info(target, ctx)
    if not crate_info:
        return [
            OutputGroupInfo(rs_rustoks_checks = depset([])),
            RsTokstyleInfo(summaries = summaries),
        ]

    # Both aspects can run on a target, so their files need different names.
    prefix = ctx.label.name + (".rs-rustoks-capture" if capture else ".rs-rustoks")

    # rust_clippy_action takes one file of ours, as clippy's config, so the
    # summaries of the dependencies go there.
    config = ctx.actions.declare_file(prefix + "/clippy.toml")
    ctx.actions.run_shell(
        outputs = [config],
        inputs = summaries,
        arguments = [config.path] + [f.path for f in summaries.to_list()],
        command = 'out="$1"; shift; cat /dev/null "$@" > "$out"',
        mnemonic = "RsTokstyleMerge",
    )

    # Outputs must be siblings of the crate's, or rustc may not find the
    # directory for its own files.
    raw = ctx.actions.declare_file(prefix + ".summary.raw", sibling = crate_info.output)
    rust_clippy_action.action(
        ctx = ctx,
        clippy_executable = ctx.executable._driver,
        process_wrapper = ctx.executable._process_wrapper,
        crate_info = crate_info,
        config = config,
        output = raw,
        extra_clippy_flags = ["--cfg=tokstyle_summary"],
    )
    summary = ctx.actions.declare_file(prefix + ".summary", sibling = crate_info.output)
    ctx.actions.run_shell(
        outputs = [summary],
        inputs = [raw],
        arguments = [raw.path, summary.path],
        command = "awk -F'\\t' '$1 == \"tokstyle\"' \"$1\" > \"$2\"",
        mnemonic = "RsTokstyleSummary",
    )

    if capture:
        out = ctx.actions.declare_file(prefix + ".out", sibling = crate_info.output)
        marker = None
    else:
        out = None
        marker = ctx.actions.declare_file(prefix + ".ok", sibling = crate_info.output)
    rust_clippy_action.action(
        ctx = ctx,
        clippy_executable = ctx.executable._driver,
        process_wrapper = ctx.executable._process_wrapper,
        crate_info = crate_info,
        config = config,
        output = out,
        success_marker = marker,
        cap_at_warnings = capture,
    )
    return [
        OutputGroupInfo(rs_rustoks_checks = depset([f for f in [out, marker] if f])),
        RsTokstyleInfo(summaries = depset([summary], transitive = deps)),
    ]

def _aspect(capture):
    return aspect(
        implementation = lambda target, ctx: _impl(target, ctx, capture),
        attr_aspects = ["deps"],
        fragments = ["cpp"],
        attrs = {
            "_driver": attr.label(
                default = Label("//rs-rustoks"),
                executable = True,
                cfg = "exec",
            ),
            "_extra_rustc_flag": attr.label(
                default = Label("@rules_rust//rust/settings:extra_rustc_flag"),
            ),
            "_per_crate_rustc_flag": attr.label(
                default = Label("@rules_rust//rust/settings:experimental_per_crate_rustc_flag"),
            ),
            "_process_wrapper": attr.label(
                default = Label("@rules_rust//util/process_wrapper"),
                executable = True,
                cfg = "exec",
            ),
        },
        provides = [RsTokstyleInfo],
        required_providers = [
            [rust_common.crate_info],
            [rust_common.test_crate_info],
        ],
        toolchains = [
            "@rules_rust//rust:toolchain_type",
            config_common.toolchain_type("@bazel_tools//tools/cpp:toolchain_type", mandatory = False),
        ],
    )

rs_rustoks_aspect = _aspect(capture = False)

_capture_aspect = _aspect(capture = True)

def _rule_impl(ctx):
    return [DefaultInfo(files = depset(transitive = [
        dep[OutputGroupInfo].rs_rustoks_checks
        for dep in ctx.attr.deps
    ]))]

def _rule(aspect):
    return rule(
        implementation = _rule_impl,
        attrs = {
            "deps": attr.label_list(
                providers = [
                    [rust_common.crate_info],
                    [rust_common.test_crate_info],
                ],
                aspects = [aspect],
            ),
        },
    )

rs_rustoks = _rule(rs_rustoks_aspect)
"""Runs rs-rustoks on `deps`."""

_rs_rustoks_output = _rule(_capture_aspect)

def rs_rustoks_test(name, target, expected):
    """Compares rs-rustoks's output on `target` with `expected`."""
    _rs_rustoks_output(
        name = name + "_output",
        testonly = True,
        deps = [target],
    )
    sh_test(
        name = name,
        srcs = [Label("//rs-rustoks:test/diff.sh")],
        args = ["$(rootpath :{}_output)".format(name), "$(rootpath {})".format(expected)],
        data = [name + "_output", expected],
    )
