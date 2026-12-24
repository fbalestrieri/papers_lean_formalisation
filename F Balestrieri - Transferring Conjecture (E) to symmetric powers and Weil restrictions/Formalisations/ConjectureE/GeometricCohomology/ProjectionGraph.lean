import ConjectureE.GeometricCohomology.TraceComparison

/-! # Residual sheets near an unramified point -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Purity

open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace
variable {k : Type} [Field k] [CharZero k]

variable {W P R : Scheme.{0}} (f : X ⟶ Y) (a : W ⟶ X)

abbrev graph : W ⟶ pullback (a ≫ f) f :=
  pullback.lift (𝟙 _) a (Category.id_comp _)

theorem graph_open [IsOpenImmersion a] [Etale (a ≫ f)] :
    IsOpenImmersion (graph f a) := by
  let w := a ≫ f
  let i : pullback w w ⟶ pullback w f :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ a)
      (by rw [Category.assoc]; exact pullback.condition)
  have he : i ≫ pullback.snd w f = pullback.snd w w ≫ a := pullback.lift_snd ..
  have hi : IsPullback i (pullback.snd w w) (pullback.snd w f) a := by
    refine IsPullback.of_right ?_ he (IsPullback.of_hasPullback w f)
    rw [show i ≫ pullback.fst w f = pullback.fst w w from pullback.lift_fst ..]
    exact IsPullback.of_hasPullback w w
  haveI : IsOpenImmersion i := MorphismProperty.of_isPullback hi.flip inferInstance
  have h : graph f a = pullback.diagonal w ≫ i := by
    apply pullback.hom_ext <;> simp [graph, i, w]
  rw [h]
  infer_instance

theorem graph_closed [IsSeparated f] : IsClosedImmersion (graph f a) :=
  MorphismProperty.of_isPullback (pullback_lift_diagonal_isPullback a f)
    (inferInstance : IsClosedImmersion (pullback.diagonal f))

/-- The extra sheets have no point over the distinguished pair of
points when its residue morphism to the base is a monomorphism. -/
theorem mem_graph (z : (pullback (a ≫ f) f : Scheme.{0}))
    (h : pullback.snd (a ≫ f) f z = (pullback.fst (a ≫ f) f ≫ a) z)
    [Mono (X.fromSpecResidueField (pullback.snd (a ≫ f) f z) ≫ f)] :
    z ∈ Set.range (graph f a) := by
  let L := pullback (a ≫ f) f
  let b := pullback.snd (a ≫ f) f
  let c := pullback.fst (a ≫ f) f
  let t := L.fromSpecResidueField z
  have H : t ≫ b = t ≫ c ≫ a := by
    let j := X.fromSpecResidueField (b z)
    let r := Spec.map (b.residueFieldMap z)
    let s := Spec.map ((c ≫ a).residueFieldMap z) ≫ Spec.map (X.residueFieldCongr h).hom
    have hr : r ≫ j = t ≫ b := b.SpecMap_residueFieldMap_fromSpecResidueField z
    have hs : s ≫ j = t ≫ c ≫ a := by
      dsimp only [s, j, b]
      rw [Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField]
      exact (c ≫ a).SpecMap_residueFieldMap_fromSpecResidueField z
    rw [← hr, ← hs]
    congr 1
    rw [← cancel_mono (j ≫ f), ← Category.assoc, hr, ← Category.assoc, hs,
      Category.assoc, Category.assoc, Category.assoc]
    exact congrArg (t ≫ ·) pullback.condition.symm
  have ht : (t ≫ c) ≫ graph f a = t := by
    apply pullback.hom_ext
    · rw [Category.assoc, graph, pullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, graph, pullback.lift_snd, Category.assoc, ← H]
  obtain ⟨y, hy⟩ : z ∈ Set.range t := by
    rw [show t = L.fromSpecResidueField z from rfl, L.range_fromSpecResidueField]
    exact rfl
  exact ⟨(t ≫ c) y, (congrArg (fun r : Spec (L.residueField z) ⟶ L => r y) ht).trans hy⟩

end
end ConjectureE.SheafLift.Purity
