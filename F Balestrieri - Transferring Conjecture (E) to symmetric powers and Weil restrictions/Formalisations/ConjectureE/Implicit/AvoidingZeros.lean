import ConjectureE.Implicit.FiniteSupport

/-! # Avoiding zeros of functions that are units along a special fibre -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Ultra.Plane
open scoped Polynomial
open Deformation
namespace FiniteSupport
variable {A B F T : Type} [CommRing A] [CommRing B] [Field F] [CommRing T]

theorem nakayama [Algebra A T] [Module.Finite A T] (a : A →+* F)
    (h : 1 ∈ Ideal.map (algebraMap A T) (RingHom.ker a)) :
    ∃ d : A, a d = 1 ∧ algebraMap A T d = 0 := by
  have he : (⊤ : Submodule A T) ≤ RingHom.ker a • (⊤ : Submodule A T) := by
    rw [Ideal.smul_top_eq_map,(Ideal.eq_top_iff_one _).mpr h,Submodule.restrictScalars_top]
  obtain ⟨d,hd,hz⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _ Module.Finite.fg_top he
  rw [RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at hd
  exact ⟨d,hd,by simpa only [Algebra.smul_def,mul_one] using hz 1 trivial⟩

def Supported (c : A →+* B) (h : B) :=
  ∀ (T : Type) [CommRing T] [Algebra A T] (q : B →+* T),
    q.comp c = algebraMap A T → Function.Surjective q → q h = 0 → Module.Finite A T

def Avoids (c : A →+* B) (a : A →+* F) (h u : B) :=
  ∃ d : A, a d = 1 ∧ c d ∈ Ideal.span {h,u}

theorem avoids (c : A →+* B) (a : A →+* F) (h u : B) (hs : Supported c h)
    (hu : u-1 ∈ Ideal.map c (RingHom.ker a)) : Avoids c a h u := by
  let J := Ideal.span {h,u}
  let T := B ⧸ J
  let q := Ideal.Quotient.mk J
  letI : Algebra A T := (q.comp c).toAlgebra
  haveI : Module.Finite A T := hs T q rfl Ideal.Quotient.mk_surjective
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
  have he : q u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hm := Ideal.mem_map_of_mem q hu
  rw [Ideal.map_map,map_sub,map_one,he,zero_sub,Ideal.neg_mem_iff] at hm
  obtain ⟨d,hd,hq⟩ := nakayama (T := T) a hm
  exact ⟨d,hd,Ideal.Quotient.eq_zero_iff_mem.mp hq⟩

theorem Avoids.nonzero {c : A →+* B} {a : A →+* F} {h u : B} (H : Avoids c a h u) :
    ∃ d : A, a d = 1 ∧ ∀ (T : Type) [CommRing T] (f : B →+* T),
      f (c d) ≠ 0 → f h = 0 → f u ≠ 0 := by
  obtain ⟨d,hd,hmem⟩ := H
  refine ⟨d,hd,fun T _ f hn he hu => hn ?_⟩
  have le : Ideal.span {h,u} ≤ RingHom.ker f := Ideal.span_le.mpr (Set.pair_subset_iff.mpr ⟨he,hu⟩)
  exact le hmem

theorem Avoids.union {c : A →+* B} {a : A →+* F} {h g u : B}
    (hh : Avoids c a h u) (hg : Avoids c a g u) : Avoids c a (h*g) u := by
  obtain ⟨d,hd,hd'⟩ := hh
  obtain ⟨e,he,he'⟩ := hg
  refine ⟨d*e,by rw [map_mul,hd,he,one_mul],?_⟩
  rw [map_mul]
  obtain ⟨α,β,e₁⟩ := Ideal.mem_span_pair.mp hd'
  obtain ⟨γ,δ,e₂⟩ := Ideal.mem_span_pair.mp he'
  rw [← e₁,← e₂]
  exact Ideal.mem_span_pair.mpr ⟨α*γ,α*h*δ + β*γ*g + β*δ*u,by ring⟩

end FiniteSupport
end
end ConjectureE.Implicit
