/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Chris Hughes, Mario Carneiro
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
@[expose] public section
namespace IsLocalRing.ResidueField
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [IsLocalRing S] [IsLocalRing T]
variable [Algebra R S] [Algebra R T]

noncomputable def mapAlgEquiv (e : S ≃ₐ[R] T) : ResidueField S ≃ₐ[R] ResidueField T where
  __ := mapEquiv e.toRingEquiv
  commutes' x := by
    change residue T (e (algebraMap R S x)) = residue T (algebraMap R T x)
    rw [e.commutes]
end IsLocalRing.ResidueField
