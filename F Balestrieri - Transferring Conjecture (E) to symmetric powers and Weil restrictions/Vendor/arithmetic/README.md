# Arithmetic library for the field Brauer group

This directory contains the 1,363 Lean modules needed for the
[Brauer–Hasse–Noether theorem](Nyll/ClassFieldTheory/GlobalClassFieldTheory/Brauer/HasseNoether.lean)
and its dependencies. The [comparison with étale cohomology](../../Formalisations/ConjectureE/SheafLift/FieldEquivalence.lean)
transfers this result to the field Brauer groups used in the transfer proofs.
See [ArithmeticReciprocity](../../Formalisations/ConjectureE/Adelic/ArithmeticReciprocity.lean)
for the resulting exact sequence.
The root Lake project builds these sources under the library name
`Nyll` with its existing Lean and mathlib 4.30.0 pins.

The files under `Nyll`, apart from `Nyll/Backport`, are drawn from
[Naganori Yamaguchi's ClassFieldTheory](https://github.com/n-yamaguchi-0729/ClassFieldTheory/tree/dd6dad148c10d51f94b4d1972d89a4fcaff89314/Nyll)
at commit `dd6dad148c10d51f94b4d1972d89a4fcaff89314`.
The selection follows imports from the arithmetic results used here.
It omits unrelated parts of that repository. The upstream
[license](LICENSE) and [notices](NOTICE) are included. Some entries
in the upstream notice refer to files outside this selection.

The files under `Nyll/Backport` adapt definitions and proofs from
[mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib)
at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
See [mathlib's license](LICENSE.mathlib) and the attribution in each file.
Both projects use Apache 2.0.

Changed files carry an adaptation notice. Changes include using the
4.30.0 names and signatures, supplying module and scalar tower instances,
and adjusting proofs for the older elaborator. The continuous representation
and cohomology definitions are named `ArithmeticContRepresentation`,
`ArithmeticContIntertwiningMap` and `arithmeticCohomology` here to avoid
collisions with the definitions already present in the pinned mathlib.
The comparison to the paper's definitions lives in
[Formalisations/ConjectureE](../../Formalisations/ConjectureE).
