import ConjectureE.SheafLift.TorusTransitions

/-! # Every étale Picard class of projective space is a multiple of the hyperplane class -/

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

open Divisor
variable {z w : Pic.Rep (P k d)} {V : (P k d).Etale} {D : Frames z} {B : Frames w}

theorem embed_zpow (v : Γ(V.left,⊤)ˣ) (m : ℤ) :
    UnitChart.unit V (v ^ m) = m • UnitChart.unit V v := by
  change atTest (Injective.ι _) V (sectionsUnits V (m • Additive.ofMul v)) = _
  rw [map_zsmul,map_zsmul]

theorem common_equation [CharZero k] (D : Frames z) :
    ∃ (m : ℤ) (c : Fin (d+1) → kˣ), ∀ (V : (P k d).Etale) (a b : Tag V),
      D.atTag a - D.atTag b =
        (UnitChart.unit V (constUnit V (c a.1)) - UnitChart.unit V (constUnit V (c b.1))) +
        m • UnitChart.unit V (transUnit a b) := by
  choose c r hc using expression D
  have H := power_rule (D := D) (c := c) (m := r) hc
  obtain ⟨m,hm⟩ := H.common
  refine ⟨m,fun i => c i 0,fun V a b => ?_⟩
  have he : c a.1 b.1 = c a.1 0 / c b.1 0 := (div_eq_iff_eq_mul.mpr (H.constants _ _ _).symm).symm
  have heq : transUnit a b ^ r a.1 b.1 = transUnit a b ^ m := by
    by_cases hab : a.1 = b.1
    · have h1 : transUnit a b = 1 := Units.ext (by
        change vector (arrow a) b.1 = 1
        rw [← hab,vector_self])
      rw [h1,one_zpow,one_zpow]
    rw [hm _ _ hab]
  have E := hc _ _ V a.2 b.2
  change D.atTag a - D.atTag b =
    UnitChart.unit V (constUnit V (c a.1 b.1) * transUnit a b ^ r a.1 b.1) at E
  rw [E,he,heq,UnitChart.unit_mul,map_div,Pic.embed_div,embed_zpow]

theorem generated [CharZero k] [IsAlgClosed k] (hB : Hyper B) (x : Pic.H (P k d)) :
    ∃ m : ℤ, x = m • Pic.cls w := by
  obtain ⟨z,rfl⟩ := Pic.onto x
  obtain ⟨D⟩ := has_frames z
  obtain ⟨m,c,hc⟩ := common_equation D
  let u := fun i => D.y i - UnitChart.unit _ (constUnit (chart k d i) (c i)) - m • B.y i
  obtain ⟨v,hv⟩ := glue_cover _ (chart_cover k d) u (by
    intro W i j a b _
    have h := hc W ⟨i,a⟩ ⟨j,b⟩
    rw [← hB,smul_sub] at h
    change res _ a (D.y i) - res _ b (D.y j) =
      (UnitChart.unit W (constUnit W (c i)) - UnitChart.unit W (constUnit W (c j))) +
        (m • res _ a (B.y i) - m • res _ b (B.y j)) at h
    unfold u
    rw [map_sub,map_sub,map_zsmul,map_sub,map_sub,map_zsmul,UnitChart.unit_res,UnitChart.unit_res]
    erw [const_res a,const_res b]
    linear_combination (norm := abel) h)
  refine ⟨m,sub_eq_zero.mp ?_⟩
  change Pic.classMap (P k d) z - m • Pic.classMap (P k d) w = 0
  rw [← map_zsmul,← map_sub,Pic.classMap]
  apply (Pic.cls_zero _).mpr
  refine ⟨v,eq_cover _ (chart_cover k d) (fun i => ?_)⟩
  rw [← sections_apply,map_sub,map_zsmul,sections_apply,sections_apply,map_sub,map_zsmul,
    res_value,res_value,← natural,hv]
  unfold u
  rw [map_sub,map_sub,map_zsmul,UnitChart.unit,proj_zero,sub_zero,D.eq,B.eq]

end
end ConjectureE.SheafLift.Projective
