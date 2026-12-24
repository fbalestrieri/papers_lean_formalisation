import ConjectureE.CurveMap.PlaneAgreement

/-! # Agreement on an étale neighbourhood of a given test point -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ConjectureEGeometry.PrincipalOrders
open scoped Polynomial nonZeroDivisors
namespace ConjectureE.CurveMap
open Family ZeroCycle PrincipalBaseChange Chow ChowPrincipalNorm ChowFiniteOrder
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Implicit.Deformation
open scoped Classical
variable {k : Type} [Field k] {U Y : Scheme.{0}}

namespace Plane
open Infinitesimal

open SheafLift

open Polynomial
open scoped TensorProduct
variable {X T V : Scheme.{0}} (p : X ⟶ space k) [IsProper p] (n : ℕ)
    {F : Type} [CommRing F]

def Near (z : space F ⟶ T) (x y : T ⟶ X) :=
  ∃ (W : Scheme.{0}) (l : W ⟶ T), Etale l ∧ Ultra.Agreement p n (l ≫ x) (l ≫ y) ∧
    ∃ a : space F ⟶ W, a ≫ l = z

variable {p n} {z : space F ⟶ T} {x y w : T ⟶ X}

theorem Near.descend (l : V ⟶ T) [Etale l] (a : space F ⟶ V) (ha : a ≫ l = z)
    (h : Near p n a (l ≫ x) (l ≫ y)) : Near p n z x y := by
  obtain ⟨W,i,_,hi,b,hb⟩ := h
  exact ⟨W,i ≫ l,inferInstance,by simpa only [Category.assoc] using hi,
    b,by rw [← Category.assoc,hb,ha]⟩

theorem Near.trans (h : Near p n z x y) (i : Near p n z y w)
    (e : x ≫ p = y ≫ p) : Near p n z x w := by
  obtain ⟨W,l,_,hl,b,hb⟩ := h
  obtain ⟨V,r,_,hr,c,hc⟩ := i
  let a := pullback.fst l r
  let d := pullback.snd l r
  have he : a ≫ l = d ≫ r := pullback.condition
  have h₁ := hl.pull a
  have h₂ := hr.pull d
  rw [← Category.assoc,← Category.assoc] at h₁ h₂
  rw [← he] at h₂
  refine ⟨_,a ≫ l,inferInstance,h₁.trans h₂ ?_,pullback.lift b c (hb.trans hc.symm),?_⟩
  · simp only [Category.assoc,e]
  rw [← Category.assoc]
  exact (congrArg (· ≫ l) (pullback.lift_fst ..)).trans hb

end Plane

end
end ConjectureE.CurveMap
