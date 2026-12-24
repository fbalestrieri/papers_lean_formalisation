import ConjectureE.Hypersurface.MovingPencil

/-! # Cutting the moving family and identifying the special fibre -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hypersurface
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension

open ZeroCycle
open RationalPoint (centre)
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {K : Type} [Field K] {D : Scheme.{0}} {i : D ⟶ X}
    {b : Spec (.of K) ⟶ X} {o : RationalPoint p}

variable {D' Z : Scheme.{0}} {l : D' ⟶ D}

namespace Moving

theorem special_cut (H : Moving j o b i m)
    {F : Poly k} {P : Poly H.R} {z : Z ⟶ H.Y} [IsClosedImmersion z]
    {δ : S ⟶ H.S} {g : S ⟶ D'} [IsClosedImmersion l]
    (hl : Cut l (i ≫ j) (i ≫ p) F) (hz : Cut z (H.f ≫ j) H.q P)
    (he : MvPolynomial.map (Spec.preimage H.e).hom P =
        MvPolynomial.map (Spec.preimage (b ≫ p)).hom F)
    (sq : IsPullback g δ l H.g) :
    ∃ w, IsPullback w δ z H.a := by
  haveI := sq.mono_snd_of_mono
  have ep : sp (Spec.preimage (b ≫ p)).hom = b ≫ p := Spec.map_preimage _
  have ee : sp (Spec.preimage H.e).hom = H.e := Spec.map_preimage _
  have h := hl.change_parameters sq (q := H.d) (Spec.preimage (b ≫ p)).hom
    (by rw [ep]; exact H.original.w)
  rw [← he,← Category.assoc,← H.agrees,Category.assoc] at h
  exact hz.compare (h.map_coefficients (by rw [ee]; exact H.special.w))

theorem prescribed_point [IsClosedImmersion l]
    {F : Poly k} (hl : Cut l (i ≫ j) (i ≫ p) F) (hj : j ≫ projectiveStructure k n = p)
    (hF : F.IsHomogeneous d) (hd : 0 < d) :
    Set.range (l ≫ i) ⊆ locus j F := by
  rintro _ ⟨x,rfl⟩
  have a : l x ∈ Set.range l := ⟨_,rfl⟩
  rw [hl.range (by rw [Category.assoc,hj]) hF hd,mem_locus] at a
  exact (mem_locus _ _).mpr a

/-- Lower the relative dimension of the moving family by one. The
parameter neighbourhood can shrink but it still contains b. -/
theorem descend [Mono j] [IsClosedImmersion l] [SmoothOfRelativeDimension m (l ≫ i ≫ p)]
    (H₀ : Moving j o b i (m+1)) (hj : j ≫ projectiveStructure k n = p) (hm : 1 ≤ m)
    {F : Poly k} (hF : F.IsHomogeneous d) (hd : 0 < d)
    (hl : Cut l (i ≫ j) (i ≫ p) F)
    (ho : centre o ∈ Set.range (l ≫ i)) (hb : b (IsLocalRing.closedPoint K) ∈ Set.range (l ≫ i)) :
    Nonempty (Moving j o b (l ≫ i) m) := by
  have sub := prescribed_point hl hj hF hd
  obtain ⟨H,P,hP,he,hst⟩ := H₀.pencil hj hF hd (sub ho) (sub hb)
  obtain ⟨Z,z,iz,hz⟩ := exists_cut (H.f ≫ j) H.q hP
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := hst hz
  let δ := pullback.snd l H.g
  let g := pullback.fst l H.g
  have sq := IsPullback.of_hasPullback l H.g
  have orig : IsPullback g (δ ≫ H.d) (l ≫ i ≫ p) (b ≫ p) := sq.paste_vert H.original
  haveI : SmoothOfRelativeDimension m (δ ≫ H.d) := dimension_on_pullback orig inferInstance
  obtain ⟨w,hw⟩ := H.special_cut hl hz he sq
  have spec : IsPullback w (δ ≫ H.d) (z ≫ H.q) H.e := hw.paste_vert H.special
  obtain ⟨r,hr,good⟩ := hz.shrink (m := m) spec
  obtain ⟨B,u,e,iu,eu,hu,_⟩ := principal_neighbourhood H.e hr
  let f := pullback.fst (z ≫ H.q) u
  let q := pullback.snd (z ≫ H.q) u
  have base := IsPullback.of_hasPullback (z ≫ H.q) u
  haveI sm := good base hu
  haveI := SmoothOfRelativeDimension.smooth m q
  haveI : IsAffineHom f :=
    MorphismProperty.pullback_fst (z ≫ H.q) u (inferInstanceAs (IsAffineHom u))
  let a := pullback.lift (f := z ≫ H.q) (g := u) w ((δ ≫ H.d) ≫ e)
    (by rw [Category.assoc,eu]; exact spec.w)
  have spec' : IsPullback a (δ ≫ H.d) q e := by
    have H' : IsPullback (a ≫ f) (δ ≫ H.d) (z ≫ H.q) (e ≫ u) := by
      rw [show a ≫ f = w from pullback.lift_fst ..,eu]
      exact spec
    exact H'.of_right (pullback.lift_snd ..) base
  let s' := pullback.lift (f := z ≫ H.q) (g := u) (u ≫ s) (𝟙 _) (by
    rw [Category.assoc,← Category.assoc s,hs,H.fixed_base,Category.comp_id,Category.id_comp])
  let t' := pullback.lift (f := z ≫ H.q) (g := u) (u ≫ t) (𝟙 _) (by
    rw [Category.assoc,← Category.assoc t,ht,H.moving_base,Category.comp_id,Category.id_comp])
  refine ⟨{
    R := B
    v := u ≫ H.v
    e := e
    base := by rw [← Category.assoc,eu,H.base]
    avoid := fun ⟨x,hx⟩ => H.avoid ⟨u x,hx⟩
    Y := _
    q := q
    smooth := sm
    integral := hz.integral_pull H.emb hm hP hd u
    f := f ≫ z ≫ H.f
    «over» := by
      rw [Category.assoc,Category.assoc,H.over,← Category.assoc z,← Category.assoc,
        show f ≫ z ≫ H.q = q ≫ u from base.w,Category.assoc,Category.assoc]
    aff := by rw [Category.assoc,Category.assoc]; infer_instance
    emb := by rw [Category.assoc,Category.assoc]; exact (H.emb.comp z).pull base
    inj := ?_
    s := s'
    t := t'
    fixed_base := pullback.lift_snd ..
    moving_base := pullback.lift_snd ..
    fixed := ?_
    moving := ?_
    S := _
    g := g
    d := δ ≫ H.d
    a := a
    original := by rw [Category.assoc]; exact orig
    special := spec'
    agrees := ?_ }⟩
  · intro T x y e₁ e₂
    apply pullback.hom_ext _ e₁
    apply (cancel_mono z).mp
    apply H.inj
    · simp only [Category.assoc,pullback.condition]
      rw [← Category.assoc,← Category.assoc,e₁]
    · simpa only [Category.assoc] using e₂
  · rw [← Category.assoc,show s' ≫ f = u ≫ s from pullback.lift_fst ..,
      Category.assoc,← Category.assoc s,hs,H.fixed,Category.assoc]
  · rw [← Category.assoc,show t' ≫ f = u ≫ t from pullback.lift_fst ..,
      Category.assoc,← Category.assoc t,ht,H.moving]
  · rw [← Category.assoc,show a ≫ f = w from pullback.lift_fst ..,← Category.assoc,hw.w,
      Category.assoc,H.agrees,← Category.assoc,← sq.w,Category.assoc]

end Moving

end
end ConjectureE.Hypersurface
