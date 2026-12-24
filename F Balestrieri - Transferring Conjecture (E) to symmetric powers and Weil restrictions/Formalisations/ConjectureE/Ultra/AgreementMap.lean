import ConjectureE.Ultra.DiagonalFamily

/-! # Proper images of point agreement and simultaneous variation -/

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

variable (q : S ⟶ space k) [IsProper q] (i : X ⟶ S) (hi : i ≫ q = p)

theorem valueAt_map (L : Type) [Field L] [Algebra k L] (z : space L ⟶ X)
    (hz : z ≫ p = toBase k L) (hi' : (z ≫ i) ≫ q = toBase k L)
    (χ : CH0 (structureMap L q) →+ ZMod n) :
    letI := extendMap_ft L p q i hi
    valueAt q n L (z ≫ i) hi' χ = valueAt p n L z hz
      (χ.comp (CH0.push _ _ (extendMap L p q i hi) (extendMap_snd L p q i hi))) := by
  letI := extendMap_ft L p q i hi
  unfold valueAt
  rw [AddMonoidHom.comp_apply,RationalPoint.push]
  congr 2
  apply Subtype.ext
  change liftPoint q (z ≫ i) hi' = liftPoint p z hz ≫ extendMap L p q i hi
  apply pullback.hom_ext
  · rw [Category.assoc,extendMap_fst,← Category.assoc]
    rw [liftPoint,liftPoint,pullback.lift_fst,pullback.lift_fst]
  rw [Category.assoc,extendMap_snd]
  exact (pullback.lift_snd ..).trans (pullback.lift_snd ..).symm

variable {p n q} {a b : T ⟶ X}

theorem Agreement.symm (h : Agreement p n a b) : Agreement p n b a :=
  fun L _ _ z hb ha χ => (h L z ha hb χ).symm

include hi in
theorem Agreement.map (h : Agreement p n a b) : Agreement q n (a ≫ i) (b ≫ i) := by
  intro L _ _ z ha hb χ
  simp only [← Category.assoc] at ha hb ⊢
  have ha' : (z ≫ a) ≫ p = toBase k L := by rw [← hi,← Category.assoc,ha]
  have hb' : (z ≫ b) ≫ p = toBase k L := by rw [← hi,← Category.assoc,hb]
  rw [valueAt_map p n q i hi L _ ha',valueAt_map p n q i hi L _ hb']
  exact h L z ha' hb' _

/-- Move both endpoints of a pair at once by pushing the agreement
on the square to each factor. -/
theorem move_pair (l r : V ⟶ pullback p p)
    (h : Agreement p n (l ≫ pullback.fst p p) (l ≫ pullback.snd p p))
    (d : Agreement (pullback.snd p p ≫ p) n l r)
    (he : l ≫ pullback.snd p p ≫ p = r ≫ pullback.snd p p ≫ p) :
    Agreement p n (r ≫ pullback.fst p p) (r ≫ pullback.snd p p) := by
  have f := d.map (pullback.fst p p) pullback.condition
  have g := d.map (pullback.snd p p) rfl
  have e : (r ≫ pullback.fst p p) ≫ p = (l ≫ pullback.fst p p) ≫ p := by
    rw [Category.assoc,Category.assoc,pullback.condition,he]
  exact (f.symm.trans h e).trans g (by
    rw [e,Category.assoc,Category.assoc,pullback.condition])

end
end ConjectureE.Ultra
