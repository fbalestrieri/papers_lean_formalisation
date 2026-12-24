/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Hill, Andrew Yang
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Topology.Basic

@[expose] public section
open CategoryTheory
namespace TopModuleCat
variable (R : Type*) [Ring R] [TopologicalSpace R]
variable {R} in
/-- The ring isomorphism between the endomorphisms of an object `M` in `TopModuleCat R` and the
continuous `R`-linear endomorphisms of `M`. -/
@[simps]
def endRingEquiv (M : TopModuleCat R) :
    End M ≃+* (M →L[R] M) where
  toFun f := TopModuleCat.Hom.hom f.asHom
  invFun f := .of (TopModuleCat.ofHom f)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
end TopModuleCat
