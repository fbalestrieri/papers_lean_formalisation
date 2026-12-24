# Conjecture (E) for symmetric powers and Weil restrictions

This Lean 4.30.0 project formalises all 15 numbered results of Francesca
Balestrieri’s *Transferring Conjecture (E) to symmetric powers and Weil restrictions* (24 December 2026).
[The result index](GOAL.md) lists the statements, their hypotheses and the
corresponding Lean files.

## The transfer theorems

Let X be a smooth projective geometrically integral variety over a number
field k. Assume that over every finite extension of k, Conjecture (E) holds
for X and the Brauer group of X modulo constants is finite.

- [Theorem 1.2](Formalisations/Transfer/ReconstructionConclusion.lean)
  proves Conjecture (E) over every finite extension for each smooth
  projective model of every positive symmetric power of X, in all dimensions.
  [The quotient formulation](Formalisations/Transfer/ReconstructionQuotient.lean)
  starts from a common nonempty open in the full permutation quotient.
  [Lemma 3.3(i)](Formalisations/Transfer/SymmetricIsomorphism.lean) assumes
  dim X ≥ 1. The proof of Theorem 1.2 handles a point separately.
- [Theorem 1.3](Formalisations/Transfer/WeilRestrictions.lean)
  proves Conjecture (E) for the Weil restriction to any subfield of k
  over every finite extension of that subfield. The proof also covers
  [any representing scheme](Formalisations/Transfer/ReconstructionWeil.lean).

Conjecture 1.1 remains a conjecture in general. The proofs use the hypotheses
in [Targets.lean](Formalisations/Transfer/Targets.lean).

## Build and check

Use the toolchain specified in `lean-toolchain`. The pinned Lake manifest
supplies mathlib and its dependencies. The first command downloads the
precompiled mathlib cache. The remaining project libraries build from source.

```sh
lake exe cache get
lake --wfail build
python3 scripts/verify.py --statements
```

[The verifier](scripts/verify.py) uses the Python standard library. It
runs the strict build, checks that the imported local modules match the
source tree and checks all 15 numbered results. It follows constants in the
statement types and proof terms. Every module in `ConjectureE` and
`ConjectureEGeometry` must contribute to a numbered result. A module in
`Transfer` can also supply one of the paper’s supporting constructions.

The verifier uses `#print axioms` on the public transfer proofs and Lean’s
`collectAxioms` on every compiled declaration in the project, including
private proofs and both external libraries.
The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
Use `--verbose` to print the individual axiom reports.

After building, use the following Lean commands to inspect the two theorems.

```lean
import Transfer

open ConjectureE.Transfer

#print SymmetricPowers
#print WeilRestrictions
#check theorem_1_2
#check theorem_1_2_of_quotient
#check theorem_1_3
#check theorem_1_3_representing
#print axioms theorem_1_2
#print axioms theorem_1_3
```

To check a single proof file after its imports have built, run
`lake env lean Formalisations/Transfer/WeilNorm.lean`.

## Source layout

All first-party proofs are under [Formalisations/](Formalisations/).

- [Transfer/](Formalisations/Transfer/) contains the paper’s results and
  [Transfer.lean](Formalisations/Transfer.lean) imports them.
- [ConjectureE/](Formalisations/ConjectureE/) supplies the arithmetic,
  geometric and cohomological results used by the transfer proofs.
- [ConjectureEGeometry/](Formalisations/ConjectureEGeometry/) contains
  constructions of zero cycles, Chow and Brauer groups, symmetric powers
  and Weil restrictions.

The two external source libraries are included under `Vendor/`.
[Class field theory](Vendor/arithmetic/README.md) supplies the
Brauer–Hasse–Noether theorem. [Resolution of singularities](Vendor/resolution/README.md)
supplies the resolution used to construct smooth projective models.
Their source revisions, adaptations, notices and licences are recorded
in those directories.
