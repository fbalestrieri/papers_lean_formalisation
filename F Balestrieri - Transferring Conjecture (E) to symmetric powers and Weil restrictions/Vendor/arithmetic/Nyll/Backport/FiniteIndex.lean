/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2021 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
module

public import Mathlib.GroupTheory.Index

@[expose] public section
namespace Subgroup
variable {G T : Type*} [Group G] [Group T] {f : G →* T}

theorem FiniteIndex.map_of_surjective (H : Subgroup G) [H.FiniteIndex] (hf : Function.Surjective f) :
    (H.map f).FiniteIndex where
  index_ne_zero := ne_zero_of_dvd_ne_zero index_ne_zero (H.index_map_dvd hf)

end Subgroup
