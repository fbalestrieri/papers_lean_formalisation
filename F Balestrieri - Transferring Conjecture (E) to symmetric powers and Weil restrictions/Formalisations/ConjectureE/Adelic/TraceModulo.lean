import ConjectureE.Adelic.CorrectedTrace

/-! # The trace modulo constants on every finite field extension -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Adelic.FlatDiagram
open ZeroCycle Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] extend_finite extend_flat extend_lfp

variable {k : Type} [Field k] {X V : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} {s : V ⟶ Spec (.of k)} (D : FlatDiagram s p)
    (L : Type) [Field L] [Algebra k L]

theorem trace_base {n : ℕ} (rank : ∀ y, D.left.finrank y = n) (a : FieldBr k) :
    D.trace (brauerPullback p a) = brauerPullback s (n • a) := by
  haveI := finiteFlatDirectImage_exact D.left
  change finiteFlatBrauerTrace D.left ((brauerPullback D.right).comp (brauerPullback p) a) = _
  rw [← brauerPullback_comp, D.over, brauerPullback_comp, AddMonoidHom.comp_apply, map_nsmul]
  exact finiteFlatTransfer_pullback D.left n rank _

theorem maps_constants [ConnectedSpace V] : Br₀ p ≤ (Br₀ s).comap D.trace := by
  rintro _ ⟨a,rfl⟩
  let y : V := Classical.arbitrary V
  exact ⟨D.left.finrank y • a, (D.trace_base
    (fun z => D.left.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace z y) a).symm⟩

def traceModulo [ConnectedSpace V] : ModuloConstants p →+ ModuloConstants s :=
  QuotientAddGroup.map (Br₀ p) (Br₀ s) D.trace D.maps_constants

theorem generates_iff [ConnectedSpace V] :
    D.Generates ↔ Function.Surjective D.traceModulo := by
  constructor
  · intro gen b
    obtain ⟨a,ha⟩ := gen b
    exact ⟨modConstants p a,ha⟩
  · intro gen b
    obtain ⟨a,ha⟩ := gen b
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (Br₀ p) a
    exact ⟨x,ha⟩

def extend : FlatDiagram (structureMap L s) (structureMap L p) where
  source := extended L (D.left ≫ s)
  left := extendMap L (D.left ≫ s) s D.left rfl
  right := extendMap L (D.left ≫ s) p D.right D.over
  over := by rw [extendMap_snd, extendMap_snd]

end
end ConjectureE.Adelic.FlatDiagram
