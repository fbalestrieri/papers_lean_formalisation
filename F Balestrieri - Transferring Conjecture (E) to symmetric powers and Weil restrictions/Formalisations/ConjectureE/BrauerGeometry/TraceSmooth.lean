import ConjectureE.BrauerGeometry.TraceLocal

/-! # Inertia-fixed lifts through a smooth morphism in characteristic zero -/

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
variable [Algebra k R] [CharZero k] [HenselianLocalRing R] {σ : R ≃ₐ[k] R}
    (hσ : ∀ a, residue R (σ a) = residue R a) (hs : ∀ a, σ (σ a) = a)

include hσ hs

theorem scalar_fixed (x : ResidueField R) : ∃ t : R, residue R t = x ∧ σ t = t := by
  obtain ⟨b,rfl⟩ := residue_surjective x
  let c := algebraMap k R (2⁻¹)
  have hc : c + c = 1 := by
    unfold c
    rw [← map_add,show (2:k)⁻¹ + 2⁻¹ = 1 from by norm_num,map_one]
  refine ⟨c * (b + σ b),?_,?_⟩
  · rw [mul_add,map_add,map_mul,map_mul,hσ,← add_mul,← map_add,hc,map_one,one_mul]
  · rw [map_mul,map_add,hs,add_comm]
    exact congrArg (· * _) (σ.commutes _)

theorem polynomial_fixed {ι : Type} (f : A →+* R)
    (hf : σ.toAlgHom.toRingHom.comp f = f)
    (x : MvPolynomial ι A →+* ResidueField R)
    (hx : x.comp C = (residue R).comp f) :
    ∃ t : MvPolynomial ι A →+* R, t.comp C = f ∧ (residue R).comp t = x ∧
        σ.toAlgHom.toRingHom.comp t = t := by
  choose v hv he using fun i => scalar_fixed hσ hs (x (MvPolynomial.X i))
  refine ⟨eval₂Hom f v, RingHom.ext (eval₂Hom_C f v),?_,?_⟩
  · apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,eval₂Hom_C]
      exact (DFunLike.congr_fun hx a).symm
    · intro i
      simpa only [RingHom.comp_apply,eval₂Hom_X'] using hv i
  · apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,eval₂Hom_C]
      exact DFunLike.congr_fun hf a
    · intro i
      simpa only [RingHom.comp_apply,eval₂Hom_X'] using he i

local notation "sσ" => spec σ.toAlgHom.toRingHom

theorem affine_fixed (p : X ⟶ space A) [Smooth p] (y : space R ⟶ space A)
    (hy : sσ ≫ y = y) (x : space (ResidueField R) ⟶ X)
    (hx : x ≫ p = spec (residue R) ≫ y) :
    ∃ z : space R ⟶ X, z ≫ p = y ∧ sσ ≫ z = z := by
  obtain ⟨B,i,a,n,hi,hr,e,ha⟩ :=
    SmoothDimension.chart_dimension p (x (closedPoint (ResidueField R)))
  obtain ⟨u,hu⟩ := over_local i x hr
  obtain ⟨g,eg,hg⟩ := ha.exists_etale_mvPolynomial
  let m := spec g
  let c := spec (C (σ := Fin n) (R := A))
  haveI : Etale m := (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom g)).mpr hg
  have E : i ≫ p = m ≫ c := by rw [e,← eg];exact (spec_comp _ _).symm
  let f := (Spec.preimage y).hom
  let w := (Spec.preimage (u ≫ m)).hom
  have ef : spec f = y := Spec.map_preimage _
  have ew : spec w = u ≫ m := Spec.map_preimage _
  have hf : σ.toAlgHom.toRingHom.comp f = f := by
    apply_fun spec
    · rw [← spec_comp,ef,hy]
    · exact fun _ _ h => congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hw : w.comp C = (residue R).comp f := by
    have hh : spec (w.comp C) = spec ((residue R).comp f) := by
      rw [← spec_comp,← spec_comp,ew,ef,Category.assoc]
      change u ≫ m ≫ c = _
      rw [← E,← Category.assoc,hu,hx]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)
  obtain ⟨v,hv,ev,fv⟩ := polynomial_fixed hσ hs f hf w hw
  obtain ⟨b,hb,eb⟩ := etale_fixed (σ := σ.toAlgHom.toRingHom) hσ m (spec v)
    (by rw [spec_comp,fv]) u (by rw [spec_comp,ev,ew])
  exact ⟨b ≫ i,by rw [Category.assoc,E,← Category.assoc,hb,
      show c = spec C from rfl,spec_comp,hv,ef],
    by rw [← Category.assoc,eb]⟩

/-- A residue-field point in a smooth fibre lifts equivariantly for an
involution which is trivial on the residue field. -/
theorem smooth_fixed (p : X ⟶ Y) [Smooth p] (y : space R ⟶ Y)
    (hy : sσ ≫ y = y) (x : space (ResidueField R) ⟶ X)
    (hx : x ≫ p = spec (residue R) ≫ y) :
    ∃ z : space R ⟶ X, z ≫ p = y ∧ sσ ≫ z = z := by
  obtain ⟨A,i,hi,he,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show y (closedPoint R) ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨u,hu⟩ := over_local i y he
  let v := pullback.lift x (spec (residue R) ≫ u)
    (show x ≫ p = (spec (residue R) ≫ u) ≫ i from by rw [Category.assoc,hu,hx])
  obtain ⟨b,hb,eb⟩ := affine_fixed hσ hs (pullback.snd p i) u
    (by rw [← cancel_mono i,Category.assoc,hu,hy]) v (pullback.lift_snd ..)
  exact ⟨b ≫ pullback.fst p i,by
    rw [Category.assoc,pullback.condition,← Category.assoc,hb,hu],
    by rw [← Category.assoc,eb]⟩

end
end ConjectureE.BrauerGeometry.Trace
