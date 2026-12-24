# Resolution of singularities

The 613 Lean modules under `Hironaka` supply the geometric input for
[strong resolution by a single blow-up](../../Formalisations/ConjectureE/BrauerGeometry/Resolution.lean).
The proof uses the smoothness and open-isomorphism conclusions of
[Kollár's Theorem 36](Hironaka/Resolution/Algebraic/Kol07/Thm36/Theorem36Assembly.lean).
The [integral case](Hironaka/Resolution/Algebraic/Kol07/Thm36/ClassClosure.lean)
applies to the blow-up of the symmetric quotient along the ideal of minors.
The [composite blow-up theorem](Hironaka/Scheme/BlowUpSequence/CompositeBlowUp.lean)
identifies the resolution with a single further blow-up over the base.
Projectivity and the marked incidence are handled in the parent project.

The algebraic sources come from
[resolutionorg/hironaka](https://github.com/resolutionorg/hironaka/tree/044d89c9455859446fc5e986667319f910e15f4b/Hironaka)
at commit `044d89c9455859446fc5e986667319f910e15f4b`.
The selection follows the imports of the three results above. It omits
the analytic library and unrelated generalizations. The files under
`Hironaka/Backport` adapt results from
[mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib)
at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.
See [the resolution library license](LICENSE),
[the mathlib license](LICENSE.mathlib) and individual source headers.
Both projects use Apache 2.0.

Lake builds these sources under the library name `Hironaka` with the
project's Lean and mathlib 4.30.0 pins. Changed files carry adaptation
notices. The changes include imports, names and signatures available
in 4.30.0, explicit scalar towers and geometric instances, transport
between definitionally equal blow-up stages and adjustments to proofs
for the older elaborator. The selection in
[Resolution/Defs.lean](Hironaka/Scheme/Resolution/Defs.lean) omits
unused packaging of projectivity via projective bundles.
The application proves projectivity directly using the
[affine chart criterion](../../Formalisations/ConjectureE/BrauerGeometry/BlowUpProjective.lean).
