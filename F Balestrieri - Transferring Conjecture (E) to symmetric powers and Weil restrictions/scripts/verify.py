#!/usr/bin/env python3
"""Build the formalisation and audit its sources and axiom dependencies."""

import argparse
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "Formalisations"
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
NAMESPACE = "ConjectureE.Transfer."
RESULTS = {
    "1.2": ("theorem_1_2", "theorem_1_2_of_quotient"),
    "1.3": ("theorem_1_3", "theorem_1_3_representing"),
    "2.1": ("lemma_2_1", "lemma_2_1_quotient"),
    "2.2": ("lemma_2_2",),
    "2.3": ("lemma_2_3",),
    "2.4": ("lemma_2_4",),
    "3.1": ("proposition_3_1",),
    "3.2": ("proposition_3_2",),
    "3.3": ("Symmetric.lemma_3_3_i", "Symmetric.lemma_3_3_ii_restrict",
            "Symmetric.lemma_3_3_ii_evaluate"),
    "3.4": ("Symmetric.proposition_3_4", "Symmetric.localRealisation_iff"),
    "3.5": ("lemma_3_5",),
    "4.1": tuple("Weil.lemma_4_1_" + part for part in ("i", "ii", "iii", "iv")),
    "4.2": ("proposition_4_2",),
    "4.3": ("proposition_4_3",),
    "4.4": ("proposition_4_4",),
}
OTHER_STATEMENTS = ("Configuration.configurationEquiv", "Weil.TensorFactors.equation_6_1")
# Auxiliary statements from the constructions in the paper. These include the
# configuration correspondence, primary decomposition and completion formulas.
SUPPLEMENTS = (
    "CompletionFactors.completion_ground",
    "CompletionFactors.continuous_completion",
    "Configuration.Marked.productIso_over",
    "Configuration.Marked.representative",
    "Configuration.Marked.singleton_evaluation_iso",
    "Configuration.Marked.zerothPower",
    "Configuration.configurationEquiv_independent",
    "Configuration.configurationEquiv_symm_iff",
    "Configuration.Λ_fibreCycle",
    "Primary.decomposition",
    "Primary.iff_unique_sum",
    "Symmetric.unramified_eq",
    "Weil.invariant_completion_sum",
    "Weil.norm_completion",
    "Weil.norm_completion_point",
    "algebraicConstantsEquiv",
    "algebraicQuotientEquiv_mk",
    "exists_weil_restriction",
    "pointApproximationAt_iff_preimage",
    "Weil.norm_rational",
)
MODULE_ROOTS = {
    "Transfer": SOURCES,
    "ConjectureE": SOURCES,
    "ConjectureEGeometry": SOURCES,
    "Nyll": ROOT / "Vendor" / "arithmetic",
    "Hironaka": ROOT / "Vendor" / "resolution",
}


def source_modules():
    """Find every local module, including the two vendored libraries."""
    modules = {"Transfer"}
    paths = {SOURCES / "Transfer.lean"}
    for library, base in MODULE_ROOTS.items():
        for path in (base / library).rglob("*.lean"):
            module = ".".join(path.relative_to(base).with_suffix("").parts)
            if module in modules:
                raise RuntimeError(f"Duplicate module {module}")
            modules.add(module)
            paths.add(path)
    sources = {p for base in (SOURCES, ROOT / "Vendor") for p in base.rglob("*.lean")}
    if sources != paths:
        raise RuntimeError(f"Unexpected source layout: {sorted(sources ^ paths)}")
    expected = {"import " + m for m in modules if m.startswith("Transfer.")}
    imports = (SOURCES / "Transfer.lean").read_text(encoding="utf-8").splitlines()
    if sorted(expected) != sorted(imports):
        raise RuntimeError("Transfer.lean must import each transfer module exactly once")
    return modules


def theorem_names():
    """Read qualified names and positions from the Lean compiler's index."""
    names = []
    for path in sorted((SOURCES / "Transfer").rglob("*.lean")):
        src = path.read_text(encoding="utf-8").splitlines()
        index = ROOT / ".lake/build/lib/lean" / path.relative_to(SOURCES).with_suffix(".ilean")
        positions = {}
        for name, pos in json.loads(index.read_bytes())["decls"].items():
            line, col = pos[4:6]
            if re.search(r"\b(?:theorem|lemma)\s+$", src[line][:col]):
                positions[line] = name
        for line, text in enumerate(src):
            if re.search(r"^(?:@\[[^]]+\]\s*)*(?:private\s+)?(?:theorem|lemma)\s", text):
                if line not in positions:
                    raise RuntimeError(f"No Lean declaration found at {path}:{line+1}")
                names.append(positions[line])
    if not names or len(set(names)) != len(names):
        raise RuntimeError("Missing or repeated theorem declarations")
    return names


def run_lean(commands):
    proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                          input=commands, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout, end="")
        raise SystemExit(proc.returncode)
    return proc.stdout


def statements():
    commands = ["import Transfer", "open ConjectureE.Transfer"]
    for number, group in RESULTS.items():
        for name in group:
            commands.extend((f"#check {name}", f"#print axioms {name}"))
        if number in ("1.2", "1.3"):
            commands.append("#print " + ("SymmetricPowers" if number == "1.2" else "WeilRestrictions"))
    for name in OTHER_STATEMENTS:
        commands.extend((f"#check {name}", f"#print axioms {name}"))
    print(run_lean("\n".join(commands) + "\n"), end="")


def audit(names, modules, verbose):
    roots = [NAMESPACE + n for group in RESULTS.values() for n in group]
    supporting = [NAMESPACE + n for n in OTHER_STATEMENTS + SUPPLEMENTS]
    commands = "import Transfer\nimport Lean\n" + "".join(
        f"#print axioms {n}\n" for n in names if not n.startswith("_private."))
    # A private name contains a numeric component that #print cannot parse.
    private = [n for n in names if n.startswith("_private.")]
    commands += """
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for s in (""" + json.dumps(private) + """ : List String) do
    let n := s.splitOn "." |>.foldl
      (fun z k => match k.toNat? with | some i => Name.num z i | none => Name.str z k) Name.anonymous
    unless env.contains n do throwError "Private theorem missing: {n}"
    let axs ← Lean.collectAxioms n
    logInfo m!"'{n}' depends on axioms: {axs}"
  -- Follow references in proof terms and types, independently of module imports.
  let numbered : Array Name := #[""" + ", ".join("`" + n for n in roots) + """]
  let supporting : Array Name := #[""" + ", ".join("`" + n for n in supporting) + """]
  let firstParty := fun m => [`Transfer, `ConjectureE, `ConjectureEGeometry].any (·.isPrefixOf m)
  let mut reached : Std.HashSet Name := {}
  let mut usedModules : Std.HashSet Name := {}
  -- The numbered results must account for the entire shared library.
  -- Supporting constructions can only justify additional Transfer modules.
  for (isNumbered, seeds) in [(true, numbered), (false, supporting)] do
    for n in seeds do
      unless env.contains n do throwError m!"Missing result {n}"
    let mut todo := seeds
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if reached.contains n then continue
      let some i := env.getModuleIdxFor? n | continue
      let mn := env.header.moduleNames[i.toNat]!
      if !firstParty mn then continue
      reached := reached.insert n
      if isNumbered || (`Transfer).isPrefixOf mn then
        usedModules := usedModules.insert mn
      let some ci := env.find? n | throwError m!"Unknown local constant {n}"
      for d in ci.getUsedConstantsAsSet.toList do
        if !reached.contains d then todo := todo.push d
  let mut total := 0
  let mut transfer := 0
  for mn in env.header.moduleNames, data in env.header.moduleData do
    if [`Transfer, `ConjectureE, `ConjectureEGeometry, `Nyll, `Hironaka].any (·.isPrefixOf mn) then
      if firstParty mn && mn != `Transfer && !usedModules.contains mn then
        throwError m!"No qualifying proof or statement uses module {mn}"
      IO.println s!"source: {mn}"
      for ci in data.constants do
        if ci.isAxiom then throwError m!"Unexpected local axiom {ci.name}"
        let axs ← Lean.collectAxioms ci.name
        total := total + 1
        if `Transfer |>.isPrefixOf mn then transfer := transfer + 1
        for a in axs do
          unless [`propext, `Quot.sound, `Classical.choice].contains a do
            throwError m!"Unexpected axiom {a} in {ci.name}"
  logInfo m!"Audited {total} local declarations, including {transfer} transfer declarations."
"""
    output = run_lean(commands)
    loaded = set(re.findall(r"^source: (.+)$", output, re.MULTILINE))
    if modules != loaded:
        raise RuntimeError(f"Source and import graphs differ: {sorted(modules ^ loaded)}")
    pattern = r"'(.+?)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    results = {}
    for match in re.finditer(pattern, output):
        results[match[1]] = {s.strip() for s in (match[2] or "").split(",") if s.strip()}
    if set(results) != set(names):
        raise RuntimeError(f"Unexpected axiom output for {set(names) ^ set(results)}")
    counts = re.search(r"Audited (\d+) local declarations, including (\d+) transfer declarations\.", output)
    if not counts or int(counts[1]) < int(counts[2]) or int(counts[2]) < len(names):
        raise RuntimeError("Incomplete audit of local declarations")
    for name in names:
        extra = results[name] - PERMITTED
        if extra:
            raise RuntimeError(f"{name} uses {sorted(extra)}")
    if verbose:
        print(re.sub(r"^source: .+\n", "", output, flags=re.MULTILINE), end="")
    else:
        print(counts[0])
    print(f"Verified the declarations for {len(RESULTS)} numbered results.")
    first_party = sum(m.split(".")[0] in {"Transfer", "ConjectureE", "ConjectureEGeometry"}
                      for m in modules if m != "Transfer")
    shared = sum(m.split(".")[0] in {"ConjectureE", "ConjectureEGeometry"} for m in modules)
    print(f"Checked {len(names)} named theorems and all {len(modules)} local module imports.")
    print(f"Every one of the {first_party} first-party proof modules contributes to a paper statement.")
    print(f"The numbered results alone use all {shared} shared proof modules.")
    print("Axioms used by their proofs:", ", ".join(sorted(set.union(*results.values()))))


def check():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verbose", action="store_true", help="print individual axiom checks")
    parser.add_argument("--statements", action="store_true", help="also print the results in paper order")
    args = parser.parse_args()
    modules = source_modules()
    subprocess.run(["lake", "--wfail", "build"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "Formalisations.lean"],
                   cwd=ROOT, check=True)
    names = theorem_names()
    required = {NAMESPACE + n for group in RESULTS.values() for n in group}
    if required - set(names):
        raise RuntimeError(f"Missing paper results: {sorted(required - set(names))}")
    audit(names, modules, args.verbose)
    if args.statements:
        statements()


if __name__ == "__main__":
    check()
