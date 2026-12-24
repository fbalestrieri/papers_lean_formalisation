#!/usr/bin/env python3
"""Check the transfer proof export. The first Lean4Lean run builds a pinned
checker from github.com/digama0/lean4lean and caches it under tmp/checkers."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path.cwd().resolve()
ELAN = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")).expanduser()
TOOLS = ELAN / "toolchains/leanprover--lean4---v4.36.0"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = {
    "con-leche": ["--verified", "--jobs=3", "--progress=10000"],
    "con-ron": ["--verified", "--jobs=3", "--progress=10000"],
    "lean4lean": ["--import"],
    "nanoda": [],
    "leanchecker-paranoid": ["--from-export"],
    "leanchecker": ["--from-export"],
}
BIN = {"nanoda": "nanoda_bin"}
ENV = dict(os.environ, LEAN_ABORT_ON_PANIC="1", LEAN_NUM_THREADS="3")
ENV["PATH"] = str(ELAN / "bin") + os.pathsep + ENV.get("PATH", "")


# Last upstream revision on the Lean 4.30 toolchain. Later primitive checks
# for Nat.mod depend on the newer Decidable.intro constructor.
L4L_REV = "6ff169050a687a4155ab1c80e03cfdc81a31e088"
L4L_REPO = "https://github.com/digama0/lean4lean.git"

# This release exports Lean4Lean.Replay.replay but its CLI only takes modules.
# Supply the same NDJSON reader as the exporter, compiled with the project pin.
# All kernel, primitive and replay code comes from the unmodified upstream revision.
DRIVER = r"""import Lean4Lean.Replay
import LeanExport.Parse

open Lean

deriving instance BEq for QuotKind
deriving instance BEq for QuotVal

/-- Dispatch the parsed export to Lean4Lean's 4.30 replay function in an empty environment. -/
def main (args : List String) : IO Unit := do
  let ["--import", file] := args | throw <| IO.userError "Expected --import FILE.ndjson"
  let input ← IO.FS.Handle.mk file .read
  let data ← LeanExport.parseStream (.ofHandle input)
  let orig := data.constMap
  if orig.isEmpty || orig.size != data.constOrder.size then
    throw <| IO.userError "Expected a nonempty export with distinct names"
  for (n, ci) in orig do
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Cannot replay unsafe or partial constant {n}"
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
  -- Adding Quot creates its three operations. Compare all four with the export below.
  let constants := ((orig.erase `Quot.mk).erase `Quot.lift).erase `Quot.ind
  IO.println s!"Lean4Lean 4.30 replaying {orig.size} constants from an empty environment"
  let (num, env) ← Lean4Lean.Replay.replay
    { newConstants := constants, checkQuot := orig.contains `Quot } (.empty .anonymous)
  for (n, ci) in orig do
    let some checked := env.constants.find? n
      | throw <| IO.userError s!"Missing constant after replay {n}"
    if let .quotInfo q := ci then
      let .quotInfo q' := checked | throw <| IO.userError s!"Expected quotient constant {n}"
      unless q == q' do throw <| IO.userError s!"Mismatched quotient constant {n}"
  IO.println s!"Lean4Lean checked {num} declarations covering {orig.size} constants"
"""
DRIVER_TARGETS = """
[[lean_lib]]
name = "LeanExport"

[[lean_exe]]
name = "lean4lean430"
root = "CheckExport"
"""


def prepare_lean4lean(tools):
    """Build the 4.30 checker once, outside the paper's module tree."""
    parser = tools / "src/lean/LeanExport/Parse.lean"
    source_id = hashlib.sha256((L4L_REV + DRIVER + DRIVER_TARGETS).encode()
                               + parser.read_bytes()).hexdigest()[:16]
    cache = ROOT / "tmp" / "checkers"
    cache.mkdir(parents=True, exist_ok=True)
    exe = cache / f"lean4lean-4.30.0-{source_id}"
    if os.access(exe, os.X_OK):
        return exe

    print(f"Building Lean4Lean {L4L_REV[:12]} for Lean 4.30.0", flush=True)
    # LEAN4LEAN_REPO can point at a local Git clone for offline builds.
    repo = os.environ.get("LEAN4LEAN_REPO", L4L_REPO)
    with tempfile.TemporaryDirectory(dir=cache) as directory:
        src = Path(directory) / "lean4lean"
        subprocess.run(["git", "clone", "--quiet", "--no-checkout", "--", repo, src],
                       env=ENV, check=True)
        subprocess.run(["git", "checkout", "--quiet", "--detach", L4L_REV],
                       cwd=src, env=ENV, check=True)
        if (src / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.30.0":
            raise ValueError("Unexpected Lean4Lean toolchain")
        # Use the project's Batteries checkout when both manifests pin the same commit.
        batteries = ROOT / ".lake/packages/batteries"
        if (batteries / ".git").is_dir():
            rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=batteries,
                                          env=ENV, text=True).strip()
            deps = json.loads((src / "lake-manifest.json").read_text())["packages"]
            if any(d["name"] == "batteries" and d["rev"] == rev for d in deps):
                dest = src / ".lake/packages/batteries"
                subprocess.run(["git", "clone", "--quiet", "--no-checkout", "--", batteries, dest],
                               env=ENV, check=True)
                url = next(d["url"] for d in deps if d["name"] == "batteries")
                subprocess.run(["git", "remote", "set-url", "origin", url], cwd=dest, check=True)
                subprocess.run(["git", "checkout", "--quiet", "--detach", rev], cwd=dest, check=True)
        (src / "LeanExport").mkdir()
        shutil.copyfile(parser, src / "LeanExport/Parse.lean")
        (src / "CheckExport.lean").write_text(DRIVER, encoding="utf-8")
        with (src / "lakefile.toml").open("a", encoding="utf-8") as file:
            file.write(DRIVER_TARGETS)
        subprocess.run(["lake", "--wfail", "build", "lean4lean430"],
                       cwd=src, env=ENV, check=True)
        (src / ".lake/build/bin/lean4lean430").replace(exe)
    return exe


def paper_targets():
    """Use exactly the same named statements as the project's axiom audit."""
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(ROOT / "scripts"))
    import verify

    names = [name for group in verify.RESULTS.values() for name in group]
    names = list(dict.fromkeys(names + list(verify.OTHER_STATEMENTS) + list(verify.SUPPLEMENTS)))
    # Keep the export order of the original Nanoda run.
    last = "theorem_1_3_representing"
    names.remove(last)
    return [verify.NAMESPACE + name for name in names + [last]]


def build_export(work, tools, output, module, targets):
    """Compile the exporter with 4.30, which can read the project's oleans."""
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, env=ENV, text=True)
    if "version 4.30.0," not in version:
        raise ValueError(f"Expected Lean 4.30.0 in the project. Got {version.strip()}")
    print(version.strip(), flush=True)
    src = tools / "src/lean"
    main = (src / "LeanExport.lean").read_text(encoding="utf-8")
    # The writer does not need the reader, which is built separately for Lean4Lean.
    if main.count("import LeanExport.Parse\n") != 1:
        raise ValueError("Unexpected exporter sources. Use the Lean 4.36.0 distribution.")
    (work / "LeanExport").mkdir()
    shutil.copyfile(src / "LeanExport/Basic.lean", work / "LeanExport/Basic.lean")
    (work / "LeanExport.lean").write_text(main.replace("import LeanExport.Parse\n", ""),
                                         encoding="utf-8")
    if module == "Transfer":
        subprocess.run(["lake", "--wfail", "build"], cwd=ROOT, env=ENV, check=True)
    commands = [f"import {module}"] + [f"#print axioms {n}" for n in targets]
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                   cwd=ROOT, env=ENV, check=True, text=True, input="\n".join(commands) + "\n")
    for base in ["LeanExport/Basic", "LeanExport"]:
        subprocess.run(["lean", "-R", ".", "-o", base + ".olean", "-c", base + ".c",
                        base + ".lean"], cwd=work, env=dict(ENV, LEAN_PATH="."), check=True)
    exe = work / "export"
    subprocess.run(["leanc", "-O3", "-o", exe, "LeanExport/Basic.c", "LeanExport.c"],
                   cwd=work, env=ENV, check=True)
    print(f"Exporting {len(targets)} targets and their dependencies from {module}", flush=True)
    with output.open("xb") as stream:
        subprocess.run(["lake", "env", exe, module, "--", *targets], cwd=ROOT, env=ENV,
                       stdout=stream, check=True)


def inspect_export(path, targets, smoke, expected=None):
    """Sanity-check the canonical NDJSON written by LeanExport. No type checking here."""
    digest = hashlib.sha256()
    names = {0: ""}
    wanted = AXIOMS | {"Quot", "Classical"}
    final = targets[-1]
    targets = set(targets)
    for n in targets:
        while n:
            wanted.add(n)
            n = n.rpartition(".")[0]
    found = set()
    axioms = []
    count = 0
    last = None
    with path.open("rb") as stream:
        header = next(stream, b"")
        digest.update(header)
        metadata = json.loads(header)["meta"]
        if metadata["lean"]["version"] != "4.30.0" or metadata["format"]["version"] != "3.1.0":
            raise ValueError(f"Unexpected export metadata {metadata}")
        for line in stream:
            digest.update(line)
            if line.startswith(b'{"in":'):
                node = json.loads(line)
                part = node.get("str")
                if part and part["pre"] in names:
                    parent = names[part["pre"]]
                    name = (parent + "." if parent else "") + part["str"]
                    if name in wanted:
                        names[node["in"]] = name
            elif line.startswith((b'{"def":', b'{"thm":', b'{"opaque":', b'{"axiom":',
                                  b'{"quot":', b'{"inductive":')):
                kind, data = next(iter(json.loads(line).items()))
                last = kind, data
                nm = names.get(data.get('name'))
                if nm in targets:
                    if kind not in ('def', 'thm') or 'value' not in data:
                        raise ValueError(f'Exported declaration {nm} has no proof or definition')
                    found.add(nm)
                if kind == "inductive":
                    count += sum(len(data[key]) for key in ["types", "ctors", "recs"])
                else:
                    count += 1
                if kind == "axiom":
                    name = names.get(data["name"])
                    if name not in AXIOMS or data["isUnsafe"]:
                        raise ValueError(f"Unexpected axiom with name index {data['name']}")
                    axioms.append(name)
    if not last or last[0] != "thm" or names.get(last[1].get("name")) != final or \
            "value" not in last[1]:
        raise ValueError(f"Expected a final theorem with a proof of {final}")
    if found != targets:
        raise ValueError(f'Missing declarations: {targets - found}')
    print(f"Checked presence of {len(found)} named targets", flush=True)
    if not smoke and sorted(axioms) != sorted(AXIOMS):
        raise ValueError(f"Unexpected axiom list {axioms}")
    sha = digest.hexdigest()
    if expected is not None and sha != expected.lower():
        raise ValueError(f"SHA-256 mismatch. Read {sha}, expected {expected}")
    print(f"{count:,} declarations ending with {final}")
    print("Axioms used by the export", ", ".join(sorted(axioms)) or "none")
    print("SHA-256", sha, flush=True)
    return sha


def run_kernel(key, tools, work, proof):
    if key == "lean4lean":
        exe = prepare_lean4lean(tools)
        print(f"Using Lean4Lean {L4L_REV[:12]} on Lean 4.30.0", flush=True)
    else:
        exe = tools / "bin" / BIN.get(key, key)
    param = proof
    if key == "nanoda":
        param = work / "nanoda.json"
        param.write_text(json.dumps({
            "use_stdin": False, "export_file_path": str(proof),
            "permitted_axioms": sorted(AXIOMS), "unpermitted_axiom_hard_error": True,
            "num_threads": 3, "nat_extension": True, "string_extension": True,
        }), encoding="utf-8")
    print(f"Starting {key}", flush=True)
    start = time.monotonic()
    proc = subprocess.run([exe, *FLAGS[key], param], cwd=work, env=ENV)
    state = "PASS" if proc.returncode == 0 else f"FAILED (exit {proc.returncode})"
    print(f"{key}  {state}  {time.monotonic() - start:.1f} s", flush=True)
    return proc.returncode == 0


def main():
    parser = argparse.ArgumentParser(description=__doc__,
        epilog="Run from Transfer_to_sym_and_weil. With no checker names, run all six in order.")
    parser.add_argument("--smoke", action="store_true",
                        help="test Nat.add_comm and Nat.mod_zero only, skipping the paper")
    parser.add_argument("kernels", nargs="*", metavar="CHECKER",
                        help="space-separated selection from " + ", ".join(FLAGS))
    parser.add_argument("--tools", type=Path, default=TOOLS, help="Lean 4.36.0 installation")
    parser.add_argument("--export-only", action="store_true", help="skip the checker runs")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--save-export", type=Path, help="keep a new proof file (about 3 GiB)")
    group.add_argument("--from-export", type=Path,
                       help="recheck an existing export instead of rebuilding from source")
    parser.add_argument("--sha256", help="require the specified export digest")
    args = parser.parse_args()
    if not (ROOT / "scripts/verify.py").is_file() or not (ROOT / "Formalisations/Transfer.lean").is_file():
        parser.error("Change into the Transfer_to_sym_and_weil directory first.")
    if args.export_only and not args.save_export:
        parser.error("--export-only needs --save-export FILE")
    checks = list(dict.fromkeys(args.kernels)) or list(FLAGS)
    if args.export_only and args.kernels:
        parser.error("--export-only does not take any checker names")
    if set(checks) - set(FLAGS):
        parser.error("unknown checker, choose from " + ", ".join(FLAGS))
    if args.save_export and args.save_export.exists():
        parser.error(f"{args.save_export} already exists. Choose a new output file.")
    tools = args.tools.expanduser().resolve()
    for key in ([] if args.export_only else checks):
        if key == "lean4lean":
            continue
        exe = tools / "bin" / BIN.get(key, key)
        if not os.access(exe, os.X_OK):
            parser.error(f"Missing checker {exe}")
    if args.smoke:
        print("Installation test only. This does not check the paper.", flush=True)
        module, targets = "Init", ["Nat.add_comm", "Nat.mod_zero"]
    else:
        module, targets = "Transfer", paper_targets()
    # Running below the project root keeps Elan on the project pin.
    (ROOT / "tmp").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "tmp") as directory:
        work = Path(directory)
        if args.from_export:
            proof = args.from_export.resolve(strict=True)
            print("Checking the supplied file. No comparison to the current source will be made.",
                  flush=True)
        else:
            proof = work / "Transfer.ndjson"
            build_export(work, tools, proof, module, targets)
        inspect_export(proof, targets, args.smoke, args.sha256)
        if args.save_export:
            # Keep one copy if the destination is on the same filesystem.
            try:
                os.link(proof, args.save_export)
            except OSError:
                with args.save_export.open("xb") as out, proof.open("rb") as src:
                    shutil.copyfileobj(src, out, length=4 * 1024 * 1024)
            print(f"Saved {args.save_export}", flush=True)
        if args.export_only:
            return
        failed = []
        for key in checks:
            try:
                passed = run_kernel(key, tools, work, proof)
            except (OSError, ValueError, subprocess.CalledProcessError) as error:
                print(f"{key}  FAILED to start  {error}", file=sys.stderr, flush=True)
                passed = False
            if not passed:
                failed.append(key)
        if failed:
            sys.exit("Did not pass: " + ", ".join(failed))
        scope = "Nat.add_comm and Nat.mod_zero only" if args.smoke else f"{len(targets)} paper targets and dependencies"
        print(f"PASS  {len(checks)}/{len(checks)} checkers  ({scope})", flush=True)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        sys.exit("Interrupted before verification finished.")
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(f"Check aborted: {error}")
