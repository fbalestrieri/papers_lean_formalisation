import ConjectureE.Core.FundamentalCycle
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # A finite geometrically integral scheme over a field is a point -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (.of k))

theorem finite_geometricallyIntegral_iso [IsFinite p] [GeometricallyIntegral p] :
    IsIso p := by
  let L := AlgebraicClosure k
  let a := toBase k L
  let q := pullback.snd p a
  let Z := pullback p a
  haveI : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton q
  haveI : IsLocallyArtinian Z := IsLocallyArtinian.of_locallyQuasiFinite q
  haveI : Subsingleton Z := subsingleton_of_preconnected_totallyDisconnected
  let x : Z := Classical.arbitrary Z
  let s := pointOfClosedPoint q x isClosed_singleton
  haveI : IsIso (s ≫ q) := by
    rw [show s ≫ q = 𝟙 _ from pointOfClosedPoint_comp q x isClosed_singleton]
    infer_instance
  letI := IsClosedImmersion.of_comp s q
  haveI : Surjective s := ⟨Function.surjective_to_subsingleton _⟩
  letI := isIso_of_isClosedImmersion_of_surjective s
  haveI : Surjective a := ⟨Function.surjective_to_subsingleton _⟩
  let P : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have ha : P a := ⟨⟨inferInstance,inferInstance⟩,inferInstanceAs (QuasiCompact (Spec.map _))⟩
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := MorphismProperty.isomorphisms _) (Q := P) (f := p) ha (IsIso.of_isIso_comp_left s q)

end
end ConjectureE
