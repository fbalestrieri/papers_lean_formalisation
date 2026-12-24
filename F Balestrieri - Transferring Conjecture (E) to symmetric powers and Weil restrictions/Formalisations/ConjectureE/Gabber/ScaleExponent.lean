import ConjectureE.Gabber.LineContraction
import ConjectureE.Gabber.MarkedCoverDetection
import ConjectureE.Gabber.ImageExponent

/-! # Killing a morphism supported on the complement of an open -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

open scoped TensorProduct
open Twisted
variable {F H J : Twisted z ⊤ r} {m : ℕ}

namespace Scale
variable (D : Scale z W)

theorem power_value (a : Point z ⊤) (i : ℕ) (x : (D.power i).line.obj a) :
    (D.power i).value a x ∈ (LinearMap.range (D.value a))^i := by
  induction i with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ i ih =>
    rw [pow_succ']
    change ((D.power i).value a).comp
      ((contract D.sectionMap (D.power i).line).app a) x ∈ _
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Ideal.zero_mem _
    | add x y hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
    | tmul x y =>
      change (D.power i).value a (D.value a y • x) ∈ _
      rw [map_smul,smul_eq_mul]
      exact Ideal.mul_mem_mul ⟨y,rfl⟩ (ih x)

theorem exponent (hd : D.Cuts) (f : F.Hom H) (hF : F.Coherent)
    (h : ∀ a : Point z ⊤, a.P.Inside W → ∀ x, f.app a x = 0) (a : Point z ⊤) :
    ∃ i : ℕ, (LinearMap.range (D.value a))^i ≤ (LinearMap.range (f.app a)).annihilator := by
  haveI := hF a
  haveI := D.bundle.finite a
  apply power_kills
  intro t x
  let y := D.value a t
  let u := Arrow.toAway a y
  have hh : (a.away y).P.Inside W := by
    apply hd (a.away y) (D.line.map u t)
    rw [value,← coeff_nat]
    exact IsLocalization.Away.algebraMap_isUnit (S := OpenPair.Left y) y
  have he : H.map u (f.app a x) = H.map u 0 := by
    rw [f.natural,h _ hh,(H.cart u).lin.zero]
  obtain ⟨i,hi⟩ := Cartesian.clear_eq (S := OpenPair.Left y) y (H.cart u) he
  rw [smul_zero] at hi
  exact ⟨i,hi⟩

theorem kills_large [CompactSpace X] (hd : D.Cuts) (f : F.Hom H) (hF : F.Coherent)
    (h : ∀ a : Point z ⊤, a.P.Inside W → ∀ x, f.app a x = 0) :
    ∃ d : ℕ, ∀ j ≥ d, ∀ (a : Point z ⊤) (y : (D.power j).line.obj a) (x : F.obj a),
      (D.power j).value a y • f.app a x = 0 := by
  obtain ⟨ι,_,u,hu⟩ := Twisted.tests z
  choose i hi using fun j => D.exponent hd f hF h (u j)
  refine ⟨Finset.univ.sup i,fun d hd' => ?_⟩
  let E := D.power d
  let g := f.comp (contract E.sectionMap F)
  have he (j : ι) (x : (F.tensor E.line).obj (u j)) : g.app (u j) x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]
    | add x y hx hy => rw [map_add,hx,hy,zero_add]
    | tmul x y =>
      have hm : i j ≤ d := (Finset.le_sup (Finset.mem_univ j)).trans hd'
      have ha := hi j (Ideal.pow_le_pow_right hm (D.power_value (u j) d y))
      change f.app (u j) (E.value (u j) y • x) = 0
      rw [map_smul]
      exact Submodule.mem_annihilator.mp ha _ ⟨x,rfl⟩
  intro a y x
  rw [← map_smul]
  exact hu g he a (x ⊗ₜ[a.R] y)

end Scale

end Twist

end
end ConjectureE.Gabber
