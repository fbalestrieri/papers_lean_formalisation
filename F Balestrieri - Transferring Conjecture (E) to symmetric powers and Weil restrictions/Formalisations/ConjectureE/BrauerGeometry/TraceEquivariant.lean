import ConjectureE.BrauerGeometry.TraceInertia

/-! # Equivariant smooth lifting over a trait with a coefficient field -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open IsLocalRing MvPolynomial
variable {ι : Type} [HenselianLocalRing R] {d : R →+* F} {c : F →+* R}
    {σ : ι → R →+* R} {τ : ι → F →+* F}
    (hd : ∀ a, d (c a) = a) (hc : ∀ i a, σ i (c a) = c (τ i a))
    (ht : ∀ i a, d (σ i a) = τ i (d a))

include hd hc

omit [HenselianLocalRing R] in
theorem lift_polynomial {J : Type} (f : A →+* R)
    (hf : ∀ i, (σ i).comp f = f) (x : MvPolynomial J A →+* F)
    (hx : x.comp C = d.comp f) (hy : ∀ i, (τ i).comp x = x) :
    ∃ t : MvPolynomial J A →+* R, t.comp C = f ∧ d.comp t = x ∧
        ∀ i, (σ i).comp t = t := by
  let v := fun j => c (x (MvPolynomial.X j))
  refine ⟨eval₂Hom f v, RingHom.ext (eval₂Hom_C f v),?_,?_⟩
  · apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,eval₂Hom_C]
      exact (DFunLike.congr_fun hx a).symm
    · intro j
      rw [RingHom.comp_apply,eval₂Hom_X']
      exact hd _
  · intro i
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,eval₂Hom_C]
      exact DFunLike.congr_fun (hf i) a
    · intro j
      rw [RingHom.comp_apply,eval₂Hom_X']
      exact (hc i _).trans (congrArg c (DFunLike.congr_fun (hy i) _))

include ht

theorem affine_lift (p : X ⟶ space A) [Smooth p] (y : space R ⟶ space A)
    (hy : ∀ i, spec (σ i) ≫ y = y) (x : space F ⟶ X)
    (hx : x ≫ p = spec d ≫ y) (he : ∀ i, spec (τ i) ≫ x = x) :
    ∃ z : space R ⟶ X, z ≫ p = y ∧ ∀ i, spec (σ i) ≫ z = z := by
  obtain ⟨B,i,a,n,hi,hr,e,ha⟩ := SmoothDimension.chart_dimension p (x (closedPoint F))
  obtain ⟨u,hu⟩ := over_local i x hr
  obtain ⟨g,eg,hg⟩ := ha.exists_etale_mvPolynomial
  let m := spec g
  let l := spec (C (σ := Fin n) (R := A))
  haveI : Etale m := (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom g)).mpr hg
  have E : i ≫ p = m ≫ l := by rw [e,← eg];exact (spec_comp _ _).symm
  let f := (Spec.preimage y).hom
  let w := (Spec.preimage (u ≫ m)).hom
  have ef : spec f = y := Spec.map_preimage _
  have ew : spec w = u ≫ m := Spec.map_preimage _
  have hf (a) : (σ a).comp f = f := by
    apply_fun spec
    · rw [← spec_comp,ef,hy]
    · exact fun _ _ h => congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hw : w.comp C = d.comp f := by
    have hh : spec (w.comp C) = spec (d.comp f) := by
      rw [← spec_comp,← spec_comp,ew,ef,Category.assoc]
      change u ≫ m ≫ l = _
      rw [← E,← Category.assoc,hu,hx]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)
  have eu (a) : spec (τ a) ≫ u = u := by rw [← cancel_mono i,Category.assoc,hu,he]
  have hw' (a) : (τ a).comp w = w := by
    apply_fun spec
    · rw [← spec_comp,ew,← Category.assoc,eu]
    · exact fun _ _ h => congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  obtain ⟨v,hv,ev,fv⟩ := lift_polynomial hd hc f hf w hw hw'
  have sur : Function.Surjective d := fun a => ⟨_,hd a⟩
  obtain ⟨b,hb,eb⟩ := Hensel.lift d sur m (spec v) u (by rw [spec_comp,ev,ew])
  refine ⟨b ≫ i,by rw [Category.assoc,E,← Category.assoc,hb,
      show l = spec C from rfl,spec_comp,hv,ef],fun a => ?_⟩
  have H : spec d ≫ spec (σ a) ≫ b = spec d ≫ b := by
    rw [← Category.assoc,spec_comp,show d.comp (σ a) = (τ a).comp d from RingHom.ext (ht a),
      ← spec_comp,Category.assoc,eb,eu]
  have H' : spec (residue R) ≫ spec (σ a) ≫ b = spec (residue R) ≫ b := by
    let r := (residue R).comp c
    have er : r.comp d = residue R := by
      ext t
      apply sub_eq_zero.mp
      change residue R (c (d t)) - residue R t = 0
      rw [← map_sub,← RingHom.mem_ker,ker_eq_maximalIdeal (residue R) residue_surjective,
        ← ker_eq_maximalIdeal d sur,RingHom.mem_ker]
      rw [map_sub,hd,sub_self]
    rw [← er,← spec_comp,Category.assoc,H,Category.assoc]
  rw [← Category.assoc,etale_local_equal m (by rw [Category.assoc,hb,spec_comp,fv]) H']

theorem smooth_lift (p : X ⟶ Y) [Smooth p] (y : space R ⟶ Y)
    (hy : ∀ i, spec (σ i) ≫ y = y) (x : space F ⟶ X)
    (hx : x ≫ p = spec d ≫ y) (he : ∀ i, spec (τ i) ≫ x = x) :
    ∃ z : space R ⟶ X, z ≫ p = y ∧ ∀ i, spec (σ i) ≫ z = z := by
  obtain ⟨A,i,hi,hu,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show y (closedPoint R) ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨u,eu⟩ := over_local i y hu
  let v := pullback.lift x (spec d ≫ u)
    (show x ≫ p = (spec d ≫ u) ≫ i from by rw [Category.assoc,eu,hx])
  obtain ⟨b,hb,eb⟩ := affine_lift hd hc ht (pullback.snd p i) u
    (by intro a;rw [← cancel_mono i,Category.assoc,eu,hy]) v (pullback.lift_snd ..) (by
      intro a
      apply pullback.hom_ext
      · rw [Category.assoc,pullback.lift_fst,he]
      rw [Category.assoc,pullback.lift_snd,← Category.assoc,spec_comp]
      rw [show (τ a).comp d = d.comp (σ a) from (RingHom.ext (ht a)).symm,
        ← spec_comp,Category.assoc]
      have h : spec (σ a) ≫ u = u := by rw [← cancel_mono i,Category.assoc,eu,hy]
      rw [h])
  exact ⟨b ≫ pullback.fst p i,by
    rw [Category.assoc,pullback.condition,← Category.assoc,hb,eu],
    by intro a;rw [← Category.assoc,eb]⟩

end
end ConjectureE.BrauerGeometry.Trace
