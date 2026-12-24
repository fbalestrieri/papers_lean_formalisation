import ConjectureE.SheafLift.GaloisLevels

/-! # Descending a finite type algebra and finitely many of its elements -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal MvPolynomial
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {E Ω B D σ : Type} [Field E] [Field Ω] [Algebra E Ω] [CommRing B] [CommRing D]
    [Algebra Ω D] (q : MvPolynomial σ Ω →ₐ[Ω] D)
    (φ : MvPolynomial σ E →+* B) (j : B →+* D)

theorem spread_unique (hq : Function.Surjective q)
    (h : j.comp φ = q.toRingHom.comp (MvPolynomial.map (algebraMap E Ω)))
    {R : Type} [CommRing R] (a b : D →+* R)
    (e : a.comp j = b.comp j) (e' : a.comp (algebraMap Ω D) = b.comp (algebraMap Ω D)) :
    a = b := by
  have he : a.comp q.toRingHom = b.comp q.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro t
      change a (q (C t)) = b (q (C t))
      rw [show q (C t) = _ from q.commutes t]
      exact DFunLike.congr_fun e' t
    · intro t
      have hh := DFunLike.congr_fun h (X t)
      rw [RingHom.comp_apply,RingHom.comp_apply,map_X] at hh
      rw [RingHom.comp_apply,RingHom.comp_apply,← hh]
      exact DFunLike.congr_fun e (φ _)
  apply RingHom.ext
  intro x
  obtain ⟨y,rfl⟩ := hq x
  exact DFunLike.congr_fun he y

theorem spread_desc (hq : Function.Surjective q) (hφ : Function.Surjective φ)
    (hj : Function.Injective j) (h : j.comp φ = q.toRingHom.comp (MvPolynomial.map (algebraMap E Ω)))
    (s : Set (MvPolynomial σ Ω)) (hs : Ideal.span s = RingHom.ker q.toRingHom)
    (hsub : s ⊆ Set.range (MvPolynomial.map (σ := σ) (algebraMap E Ω)))
    {R : Type} [CommRing R] (a : B →+* R) (b : Ω →+* R)
    (e : a.comp (φ.comp C) = b.comp (algebraMap E Ω)) :
    ∃ r : D →+* R, r.comp j = a ∧ r.comp (algebraMap Ω D) = b := by
  let m := eval₂Hom b (fun i => a (φ (X i)))
  have he : m.comp (MvPolynomial.map (σ := σ) (algebraMap E Ω)) = a.comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply,map_C]
      exact (eval₂Hom_C _ _ _).trans (DFunLike.congr_fun e.symm x)
    · intro i
      rw [RingHom.comp_apply,map_X]
      exact MvPolynomial.eval₂_X _ _ _
  have hk : RingHom.ker q.toRingHom ≤ RingHom.ker m := by
    rw [← hs,Ideal.span_le]
    intro x hx
    obtain ⟨y,rfl⟩ := hsub hx
    have hz : φ y = 0 := by
      apply hj
      rw [map_zero,← RingHom.comp_apply,h]
      exact (show (MvPolynomial.map (algebraMap E Ω)) y ∈ RingHom.ker q.toRingHom from
        hs ▸ Ideal.subset_span hx)
    rw [SetLike.mem_coe,RingHom.mem_ker,← RingHom.comp_apply,he,RingHom.comp_apply,hz,map_zero]
  let r := RingHom.liftOfSurjective q.toRingHom hq ⟨m,hk⟩
  have hr : r.comp q.toRingHom = m := RingHom.liftOfSurjective_comp _ _ _
  refine ⟨r,?_,?_⟩
  · have H : (r.comp j).comp φ = a.comp φ := by
      rw [RingHom.comp_assoc,h,← RingHom.comp_assoc,hr,he]
    apply RingHom.ext
    intro x
    obtain ⟨y,rfl⟩ := hφ x
    exact DFunLike.congr_fun H y
  · apply RingHom.ext
    intro t
    rw [RingHom.comp_apply,← q.commutes]
    exact (DFunLike.congr_fun hr (C t)).trans (eval₂Hom_C _ _ _)

theorem spread_pullback (hq : Function.Surjective q) (hφ : Function.Surjective φ)
    (hj : Function.Injective j) (h : j.comp φ = q.toRingHom.comp (MvPolynomial.map (algebraMap E Ω)))
    (s : Set (MvPolynomial σ Ω)) (hs : Ideal.span s = RingHom.ker q.toRingHom)
    (hsub : s ⊆ Set.range (MvPolynomial.map (σ := σ) (algebraMap E Ω))) :
    IsPullback (spec j) (spec (algebraMap Ω D)) (spec (φ.comp C)) (spec (algebraMap E Ω)) := by
  apply isPullback_SpecMap_of_isPushout
  apply IsPushout.mk'
  · apply CommRingCat.hom_ext
    change j.comp (φ.comp C) = (algebraMap Ω D).comp (algebraMap E Ω)
    rw [← RingHom.comp_assoc,h]
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply,RingHom.comp_apply,map_C]
    exact q.commutes _
  · intro R a b he he'
    exact CommRingCat.hom_ext (spread_unique q φ j hq h a.hom b.hom
      (congrArg CommRingCat.Hom.hom he) (congrArg CommRingCat.Hom.hom he'))
  · intro R a b e
    obtain ⟨r,ha,hb⟩ := spread_desc q φ j hq hφ hj h s hs hsub a.hom b.hom
      (congrArg CommRingCat.Hom.hom e)
    exact ⟨CommRingCat.ofHom r,CommRingCat.hom_ext ha,CommRingCat.hom_ext hb⟩

variable {k : Type} [Field k] [CharZero k]

theorem spread_polynomials (E : Level k) (s : Set (MvPolynomial σ (AlgebraicClosure k)))
    (hs : s.Finite) :
    ∃ F : Level k, E ≤ F ∧ s ⊆ Set.range (MvPolynomial.map (σ := σ)
      (algebraMap F (AlgebraicClosure k))) := by
  classical
  haveI : IsGalois k (AlgebraicClosure k) := { }
  let t := ⋃ p ∈ s, (p.coeffs : Set (AlgebraicClosure k))
  haveI : Finite t := (hs.biUnion (fun p _ => p.coeffs.finite_toSet)).to_subtype
  let L := FiniteGaloisIntermediateField.adjoin k t
  let F := E ⊔ L
  have h : t ⊆ F.toIntermediateField := (FiniteGaloisIntermediateField.subset_adjoin k t).trans
    (show L.toIntermediateField ≤ F.toIntermediateField from le_sup_right)
  refine ⟨F,le_sup_left,fun p hp => MvPolynomial.mem_range_map_iff_coeffs_subset.mpr ?_⟩
  intro x hx
  exact ⟨⟨x,h (Set.mem_iUnion₂.mpr ⟨p,hp,hx⟩)⟩,rfl⟩

theorem spread_ring (E : Level k) [Algebra (AlgebraicClosure k) D]
    [Algebra.FiniteType (AlgebraicClosure k) D] (s : Set D) (hs : s.Finite) :
    ∃ (F : Level k) (_ : E ≤ F) (B : CommRingCat.{0}) (j : B →+* D) (φ : F →+* B),
      Function.Injective j ∧ s ⊆ Set.range j ∧
      IsPullback (spec j) (spec (algebraMap (AlgebraicClosure k) D)) (spec φ)
        (spec (algebraMap F (AlgebraicClosure k))) := by
  let L := AlgebraicClosure k
  obtain ⟨m,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType L D)
  obtain ⟨t,ht⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker q.toRingHom)
  have hq' := hq
  choose x hx using hq'
  obtain ⟨F,u,hF⟩ := spread_polynomials E ((t : Set _) ∪ x '' s)
    (t.finite_toSet.union (hs.image x))
  let a := q.toRingHom.comp (MvPolynomial.map (algebraMap F L))
  let j : a.range →+* D := a.range.subtype
  let φ := a.rangeRestrict
  have hj : Function.Injective j := Subtype.val_injective
  refine ⟨F,u,.of a.range,j,φ.comp C,hj,?_,spread_pullback q φ j hq
    a.rangeRestrict_surjective hj rfl _ ht (Set.subset_union_left.trans hF)⟩
  intro d hd
  obtain ⟨p,hp⟩ := hF (Or.inr ⟨d,hd,rfl⟩)
  exact ⟨φ p,(congrArg q hp).trans (hx d)⟩

end
end ConjectureE.SheafLift
