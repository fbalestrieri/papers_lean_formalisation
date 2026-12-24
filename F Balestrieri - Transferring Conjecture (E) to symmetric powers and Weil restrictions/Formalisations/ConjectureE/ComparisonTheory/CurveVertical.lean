import ConjectureE.ComparisonTheory.CurveTransport
import ConjectureE.GeometricCohomology.Restriction.Support

/-! # Primitives in degree zero normalized by a section -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.BundleLeray

open CategoryTheory TopologicalSpace Topology Filter
open Direct Cohomology Excision
open Subdivision hiding sub
open scoped Simplicial

variable {X Y B C : TopCat.{0}} {f : X ⟶ B} {q : Y ⟶ C} {g : Y ⟶ X}
    {h : C ⟶ B} {s : C ⟶ Y} {K : Type} [CommRing K] {n k : ℕ}

variable {F G : TopCat.{0}} {U V W : Set B} {P Q : Set C}

open Lefschetz.Support (sub emb range_sub cut_sub Vanishes vanishes_iff)
open CategoryTheory.Limits AlgebraicTopology
attribute [local instance high] Submodule.module Submodule.Quotient.module

/-- A singular chain joining two vertices, obtained from the chain
homotopy assigned to any path between them. -/
theorem exists_chain [PathConnectedSpace X] (a b : Domain 0 ⟶ X) :
    ∃ c : (chains X).X 1, ∀ v : SC X K 0, deriv v c =
      v (simplex (Sing X) (ULift.up a)) - v (simplex (Sing X) (ULift.up b)) := by
  obtain ⟨H⟩ := vertex_path a b
  let h := H.singularChainComplexFunctorObjMap (ModuleCat.of ℤ ℤ)
  let y := simplex (Sing (Domain 0)) (universal 0)
  refine ⟨(h.hom 0 1).hom y,fun v => ?_⟩
  have he := h.comm 0
  rw [dNext_nat,Homotopy.prevD_chainComplex] at he
  have hz : (chains (Domain 0)).d 0 (0-1) = 0 := (chains (Domain 0)).shape _ _ (by decide)
  change (push a).f 0 = (chains (Domain 0)).d 0 (0-1) ≫ _ + _ + (push b).f 0 at he
  rw [hz,zero_comp,zero_add] at he
  have E (m : Domain 0 ⟶ X) :
      v (simplex (Sing X) (ULift.up m)) = v (((push m).f 0).hom y) := by
    change _ = v (((SSet.chainComplexMap (TopCat.toSSet.map m)
      (ModuleCat.of ℤ ℤ)).f 0).hom (simplex (Sing (Domain 0)) (universal 0)))
    rw [simplex_map]
    rfl
  rw [E a,E b,he,ModuleCat.hom_add,LinearMap.add_apply,map_add,add_sub_cancel_right]
  rfl

theorem vertex_image (a : X) (σ : (Sing X) _⦋0⦌) (ha : a = morph σ default) :
    (ULift.up (constant (Domain 0) a) : (Sing X) _⦋0⦌) = σ := by
  apply sub_ext
  intro t
  exact ha.trans (congrArg (morph σ) (Subsingleton.elim _ _))

theorem choose_on_fibre (hs : s ≫ q = 𝟙 C) (hc : ∀ y, PathConnectedSpace (fibre q y))
    (z : Y) :
    ∃ c : (chains (fibre q (q z))).X 1, ∀ v : SC Y K 0, cut (sub (q ⁻¹' {q z})) K 1 (deriv v) c =
      (v - cut (q ≫ s) K 0 v) (simplex (Sing Y) (ULift.up (constant (Domain 0) z))) := by
  let a : fibre q (q z) := ⟨z,rfl⟩
  let b : fibre q (q z) := ⟨s (q z),congrArg (fun m : C ⟶ C => m (q z)) hs⟩
  haveI := hc (q z)
  obtain ⟨c,h⟩ := exists_chain (K := K) (constant (Domain 0) a) (constant (Domain 0) b)
  refine ⟨c,fun v => ?_⟩
  rw [cut_deriv,h,cut_apply,cut_apply,LinearMap.sub_apply,cut_apply]
  rfl

/-- The path integral from the section along a chosen path in each
fibre. No continuity of the choices is required for singular cochains. -/
theorem vertical (hs : s ≫ q = 𝟙 C) (hc : ∀ y, PathConnectedSpace (fibre q y))
    (K : Type) [CommRing K] :
    ∃ A : SC Y K 1 →ₗ[K] SC Y K 0, (∀ v, A (deriv v) = v - cut (q ≫ s) K 0 v) ∧
      ∀ P : Set C, ∀ u, Vanishes u (q ⁻¹' P) → Vanishes (A u) (q ⁻¹' P) := by
  choose c H using choose_on_fibre (K := K) hs hc
  let L (u : SC Y K 1) (z : Y) := cut (sub (q ⁻¹' {q z})) K 1 u (c z)
  let A : SC Y K 1 →ₗ[K] SC Y K 0 :=
    { toFun := fun u => assign (Sing Y) (fun σ => L u (morph σ default))
      map_add' := by
        intro u v
        apply simplex_ext (P := Sing Y)
        intro σ
        simp only [assign_simplex,LinearMap.add_apply,L,map_add]
      map_smul' := by
        intro a u
        apply simplex_ext (P := Sing Y)
        intro σ
        simp only [assign_simplex,LinearMap.smul_apply,L,map_smul,RingHom.id_apply] }
  have e (u : SC Y K 1) (σ : (Sing Y) _⦋0⦌) :
      A u (simplex (Sing Y) σ) = L u (morph σ default) := assign_simplex _ _ _
  refine ⟨A,fun v => ?_,fun P u hu => ?_⟩
  · apply simplex_ext (P := Sing Y)
    intro σ
    refine (e (deriv v) σ).trans ((H _ v).trans ?_)
    rw [vertex_image (morph σ default) σ rfl]
    rfl
  · apply (vanishes_iff _ _).mpr
    intro σ hσ
    have hz : q (morph σ default) ∈ P := hσ default
    have he := hu.mono (Set.preimage_mono (Set.singleton_subset_iff.mpr hz))
    exact (e u σ).trans (DFunLike.congr_fun
      (show cut (sub (q ⁻¹' {q (morph σ default)})) K 1 u = 0 from he) _)

end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
