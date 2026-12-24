/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2020 Anne Baanen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anne Baanen
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic

@[expose] public section
namespace AlgHom
variable {K L F : Type*} [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
variable (f : L →ₐ[K] F)

@[simps! apply_coe]
noncomputable def equivFieldRange : L ≃ₐ[K] f.fieldRange := AlgEquiv.ofInjectiveField f

end AlgHom
