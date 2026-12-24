import ConjectureE.Core.BrauerSurjectiveOver
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import ConjectureE.Core.ProjectiveVariety

/-! # Connected finite étale covers of geometric fibres -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ZeroCycles AuxiliaryProduct
namespace ConjectureE
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

def TrivialCovers (X : Scheme.{0}) : Prop :=
  ∀ (T : Scheme.{0}) (a : T ⟶ X), ConnectedSpace T → IsFinite a → Etale a → IsIso a

namespace TrivialCovers

theorem of_iso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (h : TrivialCovers Y) :
    TrivialCovers X := by
  intro T a ht ha et
  haveI := h _ (a ≫ f) ht inferInstance inferInstance
  exact IsIso.of_isIso_comp_right a f

theorem of_section {X T : Scheme.{0}} [Nonempty X] [ConnectedSpace T]
    (a : T ⟶ X) [IsFinite a] [Etale a] (s : X ⟶ T) (hs : s ≫ a = 𝟙 X) : IsIso a := by
  haveI : IsIso (s ≫ a) := by rw [hs]; infer_instance
  haveI := Etale.of_comp s a
  haveI := IsClosedImmersion.of_comp s a
  have hc : IsClopen (Set.range s) := ⟨s.isClosedMap.isClosed_range, s.isOpenMap.isOpen_range⟩
  haveI : Surjective s := ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty s))⟩
  haveI := Flat.isIso_of_surjective_of_mono s
  exact IsIso.of_isIso_comp_left s a

end TrivialCovers

end
end ConjectureE
