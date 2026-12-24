import ConjectureE.Ultra.MinimalFamily
import ConjectureE.Ultra.EtaleAgreement

/-! # Finding a point in a prescribed agreement class over a pseudo-finite field -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open CurveMap ConjectureEGeometry.ChowFiniteOrder

variable {k : Type} [Field k] {X S T V : Scheme.{0}} (p : X ⟶ space k) [IsProper p] (n : ℕ)

variable {F : Type} [Field F] [CharZero F]

/-- Around a rational point of a smooth scheme choose an integral
affine open. Its rational section guarantees geometric integrality. -/
theorem geometric_patch (q : S ⟶ space F) [Smooth q] (x : space F ⟶ S) (hx : x ≫ q = 𝟙 _) :
    ∃ (A : Scheme.{0}) (j : A ⟶ S), IsOpenImmersion j ∧ GeometricallyIntegral (j ≫ q) := by
  obtain ⟨B,i,hi,y,hy⟩ := Scheme.exists_Spec_apply_eq (x (IsLocalRing.closedPoint F))
  have hr : Set.range x ⊆ Set.range i := by
    rintro _ ⟨t,rfl⟩
    exact ⟨y,by rw [hy,Subsingleton.elim t (IsLocalRing.closedPoint F)]⟩
  let z := IsOpenImmersion.lift i x hr
  obtain ⟨U,hu,integ,hc⟩ := EtaleScheme.integral_neighbourhood (i ≫ q) z
  let w := IsOpenImmersion.lift U.ι z hu
  let r := (U.ι ≫ i) ≫ q
  have hw : w ≫ r = 𝟙 _ := by
    have e : w ≫ U.ι = z := IsOpenImmersion.lift_fac ..
    have ez : z ≫ i = x := IsOpenImmersion.lift_fac ..
    unfold r
    rw [← Category.assoc,← Category.assoc,e,ez,hx]
  haveI : IsAffine U.toScheme := isAffine_of_isAffineHom U.ι
  haveI : IsAffineHom r := by infer_instance
  let t := genericMorphism (space F) ≫ w
  haveI := open_dominant_map r
  haveI := normalization_of_section r (𝟙 _) t (by rw [show t = _ ≫ _ from rfl,Category.assoc,hw,
    Category.comp_id])
  haveI : IsIntegral (pullback r r) := integral_pair r r r
  exact ⟨_,U.ι ≫ i,inferInstance,geometric_affine_of_square r⟩

omit [IsProper p] [CharZero F] in
theorem flat_other (v : T ⟶ pullback p p) [Flat v] (x : space F ⟶ X) :
    Flat (pullback.fst (v ≫ pullback.fst p p) x ≫ v ≫ pullback.snd p p) := by
  let c := IsPullback.of_hasPullback (v ≫ pullback.fst p p) x
  let d := IsPullback.of_hasPullback (pullback.fst p p) x
  let u := pullback.fst (v ≫ pullback.fst p p) x
  let a := pullback.snd (v ≫ pullback.fst p p) x
  let j := d.lift (u ≫ v) a ((Category.assoc ..).trans c.w)
  have e : IsPullback u j v (pullback.fst (pullback.fst p p) x) :=
    IsPullback.of_bot (by rw [show j ≫ pullback.snd _ _ = a from d.lift_snd ..]; exact c)
      (d.lift_fst ..).symm d
  haveI : Flat j := MorphismProperty.of_isPullback e ‹Flat v›
  haveI : Flat (pullback.fst (pullback.fst p p) x ≫ pullback.snd p p) :=
    MorphismProperty.of_isPullback (d.paste_horiz (IsPullback.of_hasPullback p p).flip).flip
      (inferInstanceAs (Flat (x ≫ p)))
  rw [← Category.assoc,show u ≫ v = j ≫ pullback.fst _ _ from e.w,Category.assoc]
  infer_instance

theorem flat_dominant [Nonempty T] [IsIntegral X] (g : T ⟶ X) [Flat g] : IsDominant g := by
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨s,-,hs⟩ := Flat.generalizingMap g
    (show genericPoint X ⤳ g t from (genericPoint_spec X).specializes trivial)
  constructor
  intro x
  apply closure_mono _ (specializes_iff_mem_closure.mp
    (show genericPoint X ⤳ x from (genericPoint_spec X).specializes trivial))
  exact Set.singleton_subset_iff.mpr ⟨s,hs⟩

theorem linked_lift [Smooth p] [IsIntegral X] (A : EtaleAgreement p n) (P : PseudoFinite F)
    (x : space F ⟶ X) (f : V ⟶ X) [Smooth f]
    (h : GeometricallyIntegral (pullback.snd f (genericMorphism X))) :
    ∃ z : space F ⟶ V, Linked p n x (z ≫ f) := by
  obtain ⟨T,v,hv,ha,w,hw⟩ := A F x
  let a := v ≫ pullback.fst p p
  let b := v ≫ pullback.snd p p
  have hw' : w ≫ a = 𝟙 _ ≫ x := by
    rw [show a = _ ≫ _ from rfl,← Category.assoc,hw,pullback.lift_fst,Category.id_comp]
  let q := pullback.snd a x
  let i := pullback.fst a x
  obtain ⟨S,j,hj,hg⟩ := geometric_patch q (pullback.lift w (𝟙 _) hw') (pullback.lift_snd ..)
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton (j ≫ q)
  haveI : Flat (i ≫ b) := flat_other p v x
  let g := j ≫ i ≫ b
  haveI := flat_dominant g
  let u := pullback.fst f g
  let r := pullback.snd f g
  haveI := geometric_dominant (IsPullback.of_hasPullback f g) h (j ≫ q)
  obtain ⟨z,hz⟩ := P.points (r ≫ j ≫ q)
  refine ⟨z ≫ u,_,a,b,inferInstance,?_,ha,z ≫ r ≫ j ≫ i,?_,?_⟩
  · rw [show a = _ ≫ _ from rfl,show b = _ ≫ _ from rfl,
      Category.assoc,Category.assoc,pullback.condition]
  · have e : i ≫ a = q ≫ x := pullback.condition
    simp only [Category.assoc,e]
    rw [← Category.assoc j q,← Category.assoc r,← Category.assoc z,hz,Category.id_comp]
  have e : u ≫ f = r ≫ g := pullback.condition
  simp only [Category.assoc,e,g]

end
end ConjectureE.Ultra
