import ConjectureE.SheafLift.PairExponent
import ConjectureE.SheafLift.CommonExponent

/-! # Evaluation of transitions on the projective torus -/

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
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

open Divisor
variable {z : Pic.Rep (P k d)} {V : (P k d).Etale} {D : Frames z}
    (w : Fin (d+1) → kˣ)

abbrev normal (w : Fin (d+1) → kˣ) (i j : Fin (d+1)) : k := (w j / w i).val
theorem normal_self (i : Fin (d+1)) : normal w i i = 1 := by rw [normal,div_self']; rfl

abbrev torus : space k ⟶ P k d :=
  affinePoint (RingHom.id _) (normal w 0) 0 (normal_self w 0)

theorem torus_eq (i : Fin (d+1)) :
    torus w = affinePoint (RingHom.id _) (normal w i) i (normal_self w i) := by
  refine affinePoint_scaled _ _ _ (normal w i 0) (fun j => ?_) _ _ _ _
  exact congrArg Units.val (show w j / w i = w 0 / w i * (w j / w 0) by
    rw [mul_comm,div_mul_div_cancel])

theorem torus_chart (i : Fin (d+1)) : Pic.Through (torus w) (chart k d i) := by
  rw [torus_eq w i]
  unfold affinePoint ProjectiveSpace.onChart
  exact Pic.through_of_lift rfl

theorem point_value {i j : Fin (d+1)} {a : V ⟶ chart k d i} {b : V ⟶ chart k d j}
    {c : kˣ} {m : ℤ} (he : Expressed D a b c m) (p : space k ⟶ V.left)
    (hp : p ≫ V.hom = torus w) :
    ∃ u : Γ(V.left,⊤)ˣ, UnitChart.unit V u = res (mid (G (P k d))) a (D.y i) -
      res _ b (D.y j) ∧ unitValue p u = c * (w j / w i) ^ m := by
  have ht := hp.trans (torus_eq w i)
  have hc : (p ≫ V.hom) ≫ projectiveStructure k d = spec (RingHom.id k) := by
    rw [ht,affinePoint_over]
  have hv : unitValue p (transUnit (V := V) ⟨i,a⟩ ⟨j,b⟩) = w j / w i :=
    Units.ext (eval_trans (V := V) ⟨i,a⟩ ⟨j,b⟩ p ht)
  refine ⟨_,he.symm,?_⟩
  rw [map_mul,map_zpow,hv,eval_const p _ hc]
  rfl

def Coefficients (D : Frames z) (c : Fin (d+1) → Fin (d+1) → kˣ)
    (m : Fin (d+1) → Fin (d+1) → ℤ) : Prop :=
  ∀ i j (V : (P k d).Etale) (a : V ⟶ chart k d i) (b : V ⟶ chart k d j),
    Expressed D a b (c i j) (m i j)

theorem power_rule {c m} (h : Coefficients D c m) : PowerRule c m := by
  intro w i j l
  let V := Pic.Meet (chart k d i) (Pic.Meet (chart k d j) (chart k d l))
  let a := Pic.fst (chart k d i) (Pic.Meet (chart k d j) (chart k d l))
  let f := Pic.snd (chart k d i) (Pic.Meet (chart k d j) (chart k d l))
  let b := f ≫ Pic.fst _ _
  let g := f ≫ Pic.snd _ _
  obtain ⟨p,hp⟩ := Pic.through_left (torus w) V (Pic.through_meet (torus_chart w i)
    (Pic.through_meet (torus_chart w j) (torus_chart w l)))
  obtain ⟨u,hu,eu⟩ := point_value w (h i j V a b) p hp
  obtain ⟨v,hv,ev⟩ := point_value w (h j l V b g) p hp
  obtain ⟨s,hs,es⟩ := point_value w (h i l V a g) p hp
  have e : u*v = s := UnitChart.unit_injective V (by
    rw [UnitChart.unit_mul,hu,hv,hs,sub_add_sub_cancel])
  rw [← eu,← ev,← es,← map_mul,e]

end
end ConjectureE.SheafLift.Projective
