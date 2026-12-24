/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2026 Yunzhou Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.RepresentationTheory.Rep.Iso
public section

universe t w u v v1 v2

variable {k : Type u} [Semiring k] {G : Type v1} {H : Type v2} [Monoid G] [Monoid H]

open CategoryTheory

namespace Rep
variable (f : H →* G) (M : Rep k G)
section ShortComplex

open Limits

variable {k : Type u} [Ring k]

instance : HasLimits (Rep.{w} k G) :=
  Adjunction.has_limits_of_equivalence (repIsoAction k G).functor

instance : HasColimits (Rep.{w} k G) :=
  Adjunction.has_colimits_of_equivalence (repIsoAction k G).functor

instance : (forget₂ (Rep.{w} k G) (ModuleCat k)).ReflectsIsomorphisms where
  reflects {X Y} f h := by
    haveI : IsIso ((forget (Rep.{w} k G)).map f) :=
      inferInstanceAs (IsIso ((forget (ModuleCat k)).map ((forget₂ (Rep k G) (ModuleCat k)).map f)))
    exact isIso_of_reflects_iso f (forget _)

instance : ReflectsLimitsOfSize.{w, w} (forget₂ (Rep.{w} k G) (ModuleCat k)) :=
  reflectsLimits_of_reflectsIsomorphisms

instance : ReflectsColimitsOfSize.{w, w} (forget₂ (Rep.{w} k G) (ModuleCat k)) :=
  reflectsColimits_of_reflectsIsomorphisms

instance : PreservesLimits (resFunctor.{w} (k := k) f) :=
  have : PreservesLimitsOfSize.{w, w} (resFunctor f ⋙ forget₂ (Rep.{w} k H) (ModuleCat k)) :=
    inferInstanceAs (PreservesLimitsOfSize.{w, w} (forget₂ (Rep.{w} k G) (ModuleCat k)))
  preservesLimits_of_reflects_of_preserves _ (forget₂ (Rep.{w} k H) (ModuleCat k))

instance : Limits.PreservesColimits (resFunctor.{w} (k := k) f) :=
  have : PreservesColimitsOfSize.{w, w} (resFunctor (k := k) f ⋙
      forget₂ (Rep.{w} k H) (ModuleCat k)) :=
    inferInstanceAs (PreservesColimitsOfSize.{w, w} (forget₂ (Rep.{w} k G) (ModuleCat k)))
  preservesColimits_of_reflects_of_preserves _ (forget₂ (Rep.{w} k H) (ModuleCat k))

/--
The instances above show that the restriction functor `res φ : Rep R G ⥤ Rep R H`
preserves and reflects exactness. -/
lemma res_map_exact {k : Type u} [CommRing k]
    (S : ShortComplex (Rep.{w} k G)) :
    (S.map (resFunctor f)).Exact ↔ S.Exact := by
  rw [ShortComplex.exact_map_iff_of_faithful]

lemma shortExact_res {k : Type u} [CommRing k] (φ : H →* G) {S : ShortComplex (Rep.{w} k G)} :
    (S.map (resFunctor φ)).ShortExact ↔ S.ShortExact := by
  constructor
  · intro h
    have h₁ := h.1
    have h₂ := h.2
    have h₃ := h.3
    rw [ShortComplex.exact_map_iff_of_faithful] at h₁
    simp only [ShortComplex.map_f, mono_iff_injective, ShortComplex.map_g,
      epi_iff_surjective] at h₂ h₃
    exact {exact := h₁, mono_f := mono_iff_injective _|>.2 h₂, epi_g := epi_iff_surjective _|>.2 h₃}
  · rintro @⟨_, mono_f, epi_g⟩
    exact {
      exact := by rwa [ShortComplex.exact_map_iff_of_faithful]
      mono_f := by simpa [mono_iff_injective] using mono_f
      epi_g := by simpa [epi_iff_surjective] using epi_g
    }

end ShortComplex
end Rep
