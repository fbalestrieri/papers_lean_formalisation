import ConjectureE.SheafLift.KummerTests

/-! # Étale local sections of smooth morphisms in characteristic zero -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.LowDegree
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open MvPolynomial
variable {k : Type} [Field k] [CharZero k] {R : Type} [CommRing R] [Algebra k R]

include k in
theorem hit_basic {ι : Type} (q : PrimeSpectrum (MvPolynomial ι R)) (P : MvPolynomial ι R)
    (h : P ∉ q.asIdeal) : ∃ t : ι → R, (eval t P) ∉ (PrimeSpectrum.comap (MvPolynomial.C (σ := ι) (R := R)) q).asIdeal := by
  let I := (PrimeSpectrum.comap C q).asIdeal
  let r := Ideal.Quotient.mk I
  let s := Ideal.Quotient.mk q.asIdeal
  let u := Ideal.Quotient.lift I (s.comp C) (fun x hx =>
    (Ideal.Quotient.eq_zero_iff_mem).mpr hx)
  have he : (eval₂Hom u (s ∘ MvPolynomial.X)).comp (MvPolynomial.map r) = s := by
    ext x
    · simp [r,u,Ideal.Quotient.lift_mk]
    · simp
  haveI : Infinite (R ⧸ I) := Infinite.of_injective _ (algebraMap k (R ⧸ I)).injective
  by_contra! hP
  have hz : MvPolynomial.map r P = 0 := by
    apply MvPolynomial.funext
    intro x
    choose t ht using fun i => Ideal.Quotient.mk_surjective (x i)
    rw [show x = r ∘ t from (funext ht).symm,← map_eval,map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hP t)
  apply h
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  change s P = 0
  rw [← he,RingHom.comp_apply,hz,map_zero]

include k in
theorem hit_open {ι : Type} (q : PrimeSpectrum (MvPolynomial ι R))
    (W : Set (PrimeSpectrum (MvPolynomial ι R))) (hw : IsOpen W) (h : q ∈ W) :
    ∃ t : ι → R, PrimeSpectrum.comap (eval t) (PrimeSpectrum.comap C q) ∈ W := by
  obtain ⟨_,⟨a,rfl⟩,hm,sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hw q h
  obtain ⟨t,ht⟩ := hit_basic (k := k) q _ ((PrimeSpectrum.mem_basicOpen a q).mp hm)
  exact ⟨t,sub ((PrimeSpectrum.mem_basicOpen _ _).mpr ht)⟩

include k in
theorem smooth_affine_section (f : X ⟶ space R) [Smooth f] (x : X) :
    ∃ (V : Scheme.{0}) (j : V ⟶ X), Etale (j ≫ f) ∧ f x ∈ Set.range (j ≫ f) := by
  obtain ⟨A,i,a,n,_,⟨y,rfl⟩,e,ha⟩ := SmoothDimension.chart_dimension f x
  obtain ⟨g,eg,hg⟩ := ha.exists_etale_mvPolynomial
  let B := MvPolynomial (Fin n) R
  let m := Spec.map (CommRingCat.ofHom g)
  let c := Spec.map (CommRingCat.ofHom (C : R →+* B))
  haveI : Etale m := (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom g)).mpr hg
  have E : i ≫ f = m ≫ c := by
    rw [e,← eg]
    unfold m c
    rw [← Spec.map_comp]
    rfl
  obtain ⟨t,u,hu⟩ := hit_open (k := k) (R := R) (ι := Fin n) (m y) (Set.range m)
    m.isOpenMap.isOpen_range ⟨y,rfl⟩
  let v := Spec.map (CommRingCat.ofHom (eval t))
  have ec : v ≫ c = 𝟙 _ := by
    unfold v c
    rw [← Spec.map_comp,← Spec.map_id]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun x => eval_C ..)
  let l := pullback.fst m v
  let r := pullback.snd m v
  have w : (l ≫ i) ≫ f = r := by
    rw [Category.assoc,E,← Category.assoc,show l ≫ m = r ≫ v from pullback.condition,
      Category.assoc,ec,Category.comp_id]
  refine ⟨_,l ≫ i,?_⟩
  rw [w,← Scheme.Hom.comp_apply,E]
  obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback m v)
    u (c (m y)) hu
  exact ⟨inferInstanceAs (Etale (pullback.snd m v)),z,hz⟩

end
end ConjectureE.SheafLift.LowDegree
