import ConjectureE.ComparisonTheory.FibreDescent

/-! # Transport of vanishing along a section and an étale map -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ComplexPoints

namespace ConjectureE.ComparisonTheory
open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.Cohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 760000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n r : ℕ}

open Curves Infinitesimal SheafLift
variable {B D E F Z W L : Scheme.{0}} {k : ℕ}

open SmoothDimension

/-- The given class restricts to zero on some nonempty affine étale chart. -/
def Killed {p : X ⟶ Spec CField} (u : Singular (points p) (ZMod n) k) : Prop :=
  ∃ (W : Scheme.{0}) (w : W ⟶ X) (_ : Etale w) (_ : IsAffine W) (_ : Nonempty W),
    restrict (analyticMap w (show w ≫ p = w ≫ p from rfl)) (ZMod n) k u = 0

variable {u : Singular (points p) (ZMod n) k}

theorem killed_of_nonempty [Nonempty Y] (w : Y ⟶ X) [Etale w] (he : w ≫ p = q)
    (h : restrict (analyticMap w he) (ZMod n) k u = 0) : Killed u := by
  obtain ⟨A,i,hi,x,-⟩ := Scheme.exists_Spec_apply_eq (Classical.arbitrary Y)
  exact ⟨Spec A,i ≫ w,inferInstance,inferInstance,⟨x⟩,Curve.zero_further i rfl h⟩

theorem killed_of_restrict (w : Y ⟶ X) [Etale w] (he : w ≫ p = q)
    (h : Killed (restrict (analyticMap w he) (ZMod n) k u)) : Killed u := by
  obtain ⟨V,i,_,_,_,hi⟩ := h
  apply killed_of_nonempty (i ≫ w) ((Category.assoc ..).trans (congrArg (fun m => i ≫ m) he))
  rw [← Curve.over_comp he (show i ≫ q = i ≫ q from rfl) _ rfl,restrict_comp]
  exact hi

theorem Killed.section {t : Singular (points q) (ZMod n) k} (ht : Killed t)
    (f : X ⟶ Y) (he : f ≫ q = p) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _) :
    Killed (restrict (analyticMap f he) (ZMod n) k t) := by
  obtain ⟨V,i,_,_,_,hi⟩ := ht
  let w := pullback.fst f i
  let v := pullback.snd f i
  have hw : w ≫ f = v ≫ i := pullback.condition
  let l := pullback.lift (i ≫ s) (𝟙 V) (show (i ≫ s) ≫ f = 𝟙 V ≫ i by simp [hs])
  haveI : Nonempty ↥(pullback f i) := ⟨l (Classical.arbitrary V)⟩
  have e : w ≫ p = v ≫ i ≫ q := by rw [← he,← Category.assoc,hw,Category.assoc]
  apply killed_of_nonempty w e
  rw [← restrict_comp,Curve.over_comp he e (Category.assoc v i q) hw]
  exact Curve.zero_further v rfl hi

theorem killed_point (hk : 0 < k) [Nonempty X] [SmoothOfRelativeDimension 0 p]
    (u : Singular (points p) (ZMod n) k) : Killed u := by
  haveI := SmoothOfRelativeDimension.smooth 0 p
  haveI : Etale p := (Etale.iff_smoothOfRelativeDimension_zero p).mpr inferInstance
  obtain ⟨x,hx,-⟩ := GeometricCohomology.Jet.point_in p isOpen_univ.isLocallyClosed Set.univ_nonempty
  have he : x ≫ p = 𝟙 _ := hx.trans (Spec.map_id _)
  haveI : Etale (x ≫ p) := by rw [he];infer_instance
  haveI := Etale.of_comp x p
  apply killed_of_nonempty x he
  let z := 𝟙 (Spec CField)
  haveI : Subsingleton ↥(points z) := by
    constructor
    intro a b
    apply Subtype.ext
    have e : a.val ≫ z = b.val ≫ z := a.property.trans b.property.symm
    simpa [z] using e
  haveI : Nonempty ↥(points z) := ⟨⟨z,by exact (Category.id_comp _).trans (Spec.map_id _).symm⟩⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  haveI := contractible_zero (points z) (ZMod n) r
  exact Subsingleton.elim _ _

end
end ConjectureE.ComparisonTheory
