import ConjectureE.GeometricCohomology.FiniteChoices

/-! # Interpolating singular cochains along a finite refinement -/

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

abbrev full (X : TopCat.{0}) (K : Type) [Field K] (n : ℕ) :=
  localCochain (⊤ : Opens X) K n

theorem shrink_surjective (i : W ≤ V) (K : Type) [Field K] (n : ℕ) :
    Function.Surjective (shrink i K n) :=
  extend_singular (i := incl i) (fun _ _ h => Subtype.ext (congrArg (fun z : space (V : Set X) => z.val) h)) K n

/-- Use a cochain selected at a distinguished point in each simplex. -/
def patch (u : X → full X K n) : full X K n :=
  assign (Sing (space ((⊤ : Opens X) : Set X))) (fun σ =>
    u ((Subdivision.morph σ) (ULift.up (Subdivision.vertices n 0))).val (simplex _ σ))

theorem shrink_patch (u : X → full X K n) (v : full X K n) (V : Opens X)
    (h : ∀ y ∈ V, shrink (show V ≤ ⊤ from le_top) K n (u y) = shrink le_top K n v) :
    shrink (show V ≤ ⊤ from le_top) K n (patch u) = shrink le_top K n v := by
  let i : space (V : Set X) ⟶ space ((⊤ : Opens X) : Set X) := incl le_top
  apply simplex_ext (P := Sing (space (V : Set X)))
  intro σ
  have he (v : full X K n) : shrink (show V ≤ ⊤ from le_top) K n v
      (simplex (Sing (space (V : Set X))) σ) = v (simplex _ ((TopCat.toSSet.map i).app _ σ)) := by
    change v (((SSet.chainComplexMap (TopCat.toSSet.map i) (ModuleCat.of ℤ ℤ)).f n).hom _) = _
    rw [simplex_map]
  refine (he (patch u)).trans ?_
  erw [patch,assign_simplex]
  let p := Subdivision.morph σ (ULift.up (Subdivision.vertices n 0))
  have hv := DFunLike.congr_fun (h p.val p.property) (simplex (Sing (space (V : Set X))) σ)
  exact (he (u p.val)).symm.trans hv

theorem common_shrink {A : Type} (u : A → full X K n) (v : full X K n)
    (hx : x ∈ V) {J : Set A} (hJ : J.Finite)
    (h : ∀ i ∈ J, toStalk (show x ∈ (⊤ : Opens X) from True.intro) K n (u i) =
      toStalk (show x ∈ (⊤ : Opens X) from True.intro) K n v) :
    ∃ (W : Opens X) (_ : W ≤ V) (_ : x ∈ W),
      ∀ i ∈ J, shrink (show W ≤ ⊤ from le_top) K n (u i) = shrink le_top K n v := by
  induction J, hJ using Set.Finite.induction_on with
  | empty => exact ⟨V,le_rfl,hx,by simp⟩
  | @insert a J _ _ ih =>
    obtain ⟨W,hw,hy,hu⟩ := ih (fun i hi => h i (Set.mem_insert_of_mem _ hi))
    obtain ⟨P,hp,i,j,he⟩ := germ_eq _ _ (h a (Set.mem_insert _ _))
    refine ⟨W ⊓ P,le_trans inf_le_left hw,⟨hy,hp⟩,?_⟩
    intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · have h' := congrArg (shrink (show W ⊓ P ≤ P from inf_le_right) K n) he
      rwa [shrink_comp,shrink_comp] at h'
    · have h' := congrArg (shrink (show W ⊓ P ≤ W from inf_le_left) K n) (hu b hb)
      rwa [shrink_comp,shrink_comp] at h'

end Node.SingularSheaf

end
end ConjectureE.GeometricCohomology
