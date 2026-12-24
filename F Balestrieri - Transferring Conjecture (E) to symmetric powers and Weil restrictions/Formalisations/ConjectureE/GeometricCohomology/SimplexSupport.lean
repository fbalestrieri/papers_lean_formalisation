import ConjectureE.GeometricCohomology.SmallCochainExact

/-! # Singular cochains supported away from a subspace -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Excision

open CategoryTheory AlgebraicTopology

open scoped Simplicial
open Cohomology Subdivision
variable {K : Type} [CommRing K] {n : ℕ}
    {X Y Z A B C : TopCat.{0}}
    {i : A ⟶ X} {j : B ⟶ Y} {f : Y ⟶ X}

abbrev cut (f : Y ⟶ X) (K : Type) [CommRing K] (n : ℕ) :
    SC X K n →ₗ[K] SC Y K n := res (push f) K n

abbrev image (f : Y ⟶ X) (σ : (Sing Y) _⦋n⦌) : (Sing X) _⦋n⦌ :=
  (TopCat.toSSet.map f).app _ σ

theorem image_apply (f : Y ⟶ X) (σ : (Sing Y) _⦋n⦌) (t : Simplex n) :
    morph (image f σ) (ULift.up t) = f (morph σ (ULift.up t)) := rfl

theorem image_injective (hf : Function.Injective f) :
    Function.Injective (image (n := n) f) := by
  intro σ τ h
  apply sub_ext
  intro t
  apply hf
  exact congrArg (fun s => morph s (ULift.up t)) h

theorem cut_apply (f : Y ⟶ X) (u : SC X K n) (σ : (Sing Y) _⦋n⦌) :
    cut f K n u (simplex (Sing Y) σ) = u (simplex (Sing X) (image f σ)) :=
  congrArg u (simplex_map (TopCat.toSSet.map f) σ)

theorem cut_deriv (f : Y ⟶ X) (u : SC X K n) :
    cut f K (n+1) (deriv u) = deriv (cut f K n u) :=
  (d_map (push f) (RingHom.id K) u (n+1)).symm

theorem cut_comp (g : Z ⟶ Y) (f : Y ⟶ X) (u : SC X K n) :
    cut (g ≫ f) K n u = cut g K n (cut f K n u) := by
  rw [cut,push,CategoryTheory.Functor.map_comp]
  rfl

def Inside (S : Set X) (σ : (Sing X) _⦋n⦌) : Prop :=
  ∀ t : Simplex n, morph σ (ULift.up t) ∈ S

/-- A simplex lying inside an embedded subspace has a continuous lift. -/
theorem lift_simplex (hi : Topology.IsEmbedding i)
    {σ : (Sing X) _⦋n⦌} (h : Inside (Set.range i) σ) :
    ∃ τ : (Sing A) _⦋n⦌, image i τ = σ := by
  choose g hg using h
  have hc : Continuous (fun t : Domain n => g t.down) := by
    apply hi.isInducing.continuous_iff.mpr
    rw [show i ∘ (fun t : Domain n => g t.down) = morph σ from funext (fun t => hg t.down)]
    exact (morph σ).hom.continuous
  exact ⟨ULift.up (TopCat.ofHom ⟨_,hc⟩),sub_ext hg⟩

theorem cut_zero_iff (hi : Topology.IsEmbedding i) (u : SC X K n) :
    cut i K n u = 0 ↔
      ∀ σ, Inside (Set.range i) σ → u (simplex (Sing X) σ) = 0 := by
  constructor
  · intro hu σ h
    obtain ⟨τ,rfl⟩ := lift_simplex hi h
    exact (cut_apply i u τ).symm.trans (DFunLike.congr_fun hu _)
  · intro h
    apply simplex_ext (P := Sing A)
    intro σ
    exact (cut_apply i u σ).trans (h _ (fun t => ⟨_,rfl⟩))

end Node.Excision

end
end ConjectureE.GeometricCohomology
