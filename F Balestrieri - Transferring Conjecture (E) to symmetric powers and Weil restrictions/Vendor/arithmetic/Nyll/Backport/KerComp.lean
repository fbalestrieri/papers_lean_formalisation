/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2020 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

theorem MonoidHom.ker_comp_of_injective {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (g : B →* C) (hg : Function.Injective g) : (g.comp f).ker = f.ker := by
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, ← map_one g, hg.eq_iff]
