import ConjectureE.Adelic.FlatDiagram

/-! # Pullback on Brauer groups after scalar extension -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE
open ZeroCycle Brauer Adelic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} (p : X ⟶ Spec (.of k))

variable (g : Y ⟶ X)

/-- Surjectivity of Brauer pullback over every finite extension,
including the trivial one. -/
def BrauerSurjectiveOver : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] [Module.Finite k L],
    Function.Surjective (brauerPullback (extendMap L (g ≫ p) p g rfl))

theorem projection_self_iso : IsIso (projection k p) := by
  haveI : IsIso (toBase k k) := by rw [toBase_self]; infer_instance
  exact inferInstanceAs (IsIso (pullback.fst p (toBase k k)))

theorem BrauerSurjectiveOver.base (onto : BrauerSurjectiveOver p g) :
    Function.Surjective (brauerPullback g) := by
  haveI := projection_self_iso p
  haveI := projection_self_iso (g ≫ p)
  let e := extendMap k (g ≫ p) p g rfl
  have eq : g ≫ inv (projection k p) = inv (projection k (g ≫ p)) ≫ e := by
    apply (cancel_mono (projection k p)).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc,
      extendMap_fst, IsIso.inv_hom_id_assoc]
  intro b
  obtain ⟨a,ha⟩ := onto k (brauerPullback (projection k (g ≫ p)) b)
  refine ⟨brauerPullback (inv (projection k p)) a, ?_⟩
  rw [← AddMonoidHom.comp_apply, ← brauerPullback_comp, eq, brauerPullback_comp,
    AddMonoidHom.comp_apply, ha, ← AddMonoidHom.comp_apply, ← brauerPullback_comp,
    IsIso.inv_hom_id, brauerPullback_id]
  rfl

end
end ConjectureE
