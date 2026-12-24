import ConjectureE.GeometricCohomology.ConstantAugmentation

/-! # Exactness in degree zero and the injective resolution -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.SingularSheaf

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}
    {F G H : X.Sheaf (ModuleCat.{0} K)} {x : X} {V W : Opens X}

open Cohomology Excision
open scoped Simplicial
open Subdivision (SC deriv)
variable {n : ℕ} {Y B : TopCat.{0}}

open Filter Topology

variable {a b c : ℕ}

theorem full_injective (x : X) (K : Type) [Field K] :
    Function.Injective (fun a : K => fullGerm x K 0 (constCochain ⊤ K a)) := by
  intro a b he
  obtain ⟨W,hw,i,j,e⟩ := germ_eq _ _ he
  rw [shrink_const,shrink_const] at e
  let Y := space (W : Set X)
  let σ : (Sing Y) _⦋0⦌ := ULift.up (constant (Domain 0) (⟨x,hw⟩ : Y))
  exact (const_apply a σ).symm.trans ((DFunLike.congr_fun e (simplex (Sing Y) σ)).trans
    (const_apply b σ))

theorem constant_cut (u : localCochain V K 0) (y : space (V : Set X)) :
    ∃ a : K, cut (constant (space (W : Set X)) y) K 0 u = constCochain W K a := by
  let Y := space (V : Set X)
  let σ : (Sing Y) _⦋0⦌ := ULift.up (constant (Domain 0) y)
  refine ⟨u (simplex (Sing Y) σ),simplex_ext (P := Sing (space (W : Set X))) ?_⟩
  intro τ
  exact (cut_apply _ _ τ).trans (const_apply _ τ).symm

theorem aug_stalk_exact (h : LocallyContractibleSpace X)
    (u : Extension.stalk (sheaf X K 0) x)
    (hu : (stalkMap (sheafD X K 0 1) x).hom u = 0) :
    ∃ v, (stalkMap (aug X K) x).hom v = u := by
  obtain ⟨V,hx,v,hv,rfl⟩ := represent_cycle u hu
  obtain ⟨W,hw,i,y,⟨H⟩⟩ := contract_inclusion h hx
  obtain ⟨a,ha⟩ := constant_cut (W := W) v y
  have he : shrink i K 0 v = constCochain W K a :=
    (same_zero_cochain H (K := K) ⟨v,hv⟩).trans ha
  refine ⟨scalar x K a,?_⟩
  rw [aug_scalar]
  refine (germ_shrink (show W ≤ ⊤ from le_top) hw (constCochain ⊤ K a)).symm.trans ?_
  rw [shrink_const,← he,germ_shrink]

end Node.SingularSheaf

end
end ConjectureE.GeometricCohomology
