import ConjectureE.SheafLift.GlobalCoordinates

/-! # A trivial hyperplane class forces a constant map on a proper variety -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Projective
open ProjectiveSpace ConjectureEGeometry.AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

variable {L A : Type} [Field L] [CharZero L] [CommRing A]
    {z : Pic.Rep (P k d)} {D : Frames z} {f : X ⟶ P k d}
    (p : X ⟶ space L) [IsProper p] [GeometricallyIntegral p]

theorem eval_same {x y : space A ⟶ X} (h : x ≫ p = y ≫ p) (a : Γ(X,⊤)) :
    evalAt x a = evalAt y a := by
  obtain ⟨t,rfl⟩ := (scalar_bijective p).2 a
  exact (eval_coord x p t).trans
    ((congrArg (fun m => (Spec.preimage m).hom t) h).trans (eval_coord y p t).symm)

theorem agree (hD : Hyper D) (hz : cohomologicalPullback f 1 (Pic.cls z) = 0)
    {x y : space A ⟶ X} (h : x ≫ p = y ≫ p)
    (e : (x ≫ f) ≫ projectiveStructure k d = (y ≫ f) ≫ projectiveStructure k d)
    {c g : k →+* A} {v w : Fin (d+1) → A} {i j : Fin (d+1)} {hi : v i = 1} {hj : w j = 1}
    (hx : x ≫ f = affinePoint c v i hi) (hy : y ≫ f = affinePoint g w j hj) :
    x ≫ f = y ≫ f := by
  rw [hx,hy,affinePoint_over,affinePoint_over] at e
  have E : c = g := congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  subst g
  obtain ⟨r,hr⟩ := coordinates_global hD hz
  obtain ⟨a,ha⟩ := hr A x c v i hi hx
  obtain ⟨b,hb⟩ := hr A y c w j hj hy
  rw [hx,hy]
  refine affinePoint_scaled c v w ((b⁻¹).val * a.val) (fun l => ?_) i j hi hj
  rw [mul_assoc,← ha,eval_same p h, hb,← mul_assoc,Units.inv_mul,one_mul]

theorem constant_map (hD : Hyper D) (hz : cohomologicalPullback f 1 (Pic.cls z) = 0)
    (s : space L ⟶ X) (hs : s ≫ p = 𝟙 _)
    {t : space L ⟶ space k} (ht : f ≫ projectiveStructure k d = p ≫ t) :
    f = p ≫ s ≫ f := by
  let c := (Spec.preimage t).hom
  obtain ⟨v,i,hi,he⟩ := exists_coordinates c (s ≫ f)
    (by rw [Category.assoc,ht,← Category.assoc,hs,Category.id_comp]
        exact (Spec.map_preimage t).symm)
  obtain ⟨C,hC⟩ := coordinate_cover f
  apply C.openCover.hom_ext
  intro j
  obtain ⟨g,w,l,hl,h⟩ := hC j
  let u := C.f j ≫ p
  have hu : C.f j ≫ p = (u ≫ s) ≫ p := by rw [Category.assoc,hs,Category.comp_id]
  have hv : ((u ≫ s) ≫ f) = u ≫ affinePoint c v i hi := by rw [Category.assoc,he]
  rw [affinePoint_natural_morphism] at hv
  change C.f j ≫ f = C.f j ≫ p ≫ s ≫ f
  rw [← Category.assoc,← Category.assoc]
  apply agree p hD hz hu _ h hv
  rw [Category.assoc,Category.assoc,ht,← Category.assoc,← Category.assoc]
  exact congrArg (· ≫ t) hu

end
end ConjectureE.SheafLift.Projective
