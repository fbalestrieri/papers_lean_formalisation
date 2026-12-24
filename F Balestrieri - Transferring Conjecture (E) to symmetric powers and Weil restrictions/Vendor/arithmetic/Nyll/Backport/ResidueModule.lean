/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Chris Hughes, Mario Carneiro
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
@[expose] public section

noncomputable abbrev IsLocalRing.ResidueField.instModule {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] :
    Module (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) :=
  @Algebra.toModule _ _ _ _ IsLocalRing.ResidueField.instAlgebra
