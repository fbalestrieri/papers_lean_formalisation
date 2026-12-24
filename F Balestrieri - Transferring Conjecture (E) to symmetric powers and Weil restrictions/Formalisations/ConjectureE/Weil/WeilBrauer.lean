import ConjectureE.Weil.WeilGeometry
import ConjectureE.Core.BrauerSurjectiveOver

/-! # Brauer transfers for Weil restriction

The corestriction of the pullback along evaluation carries constant
classes to constants and therefore induces a map on the quotients.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ZeroCycles WeilEvaluation EtaleBrauer
open scoped TensorProduct
namespace ConjectureE.Weil
open Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F E : Type} [Field F] [Field E] [Algebra F E] [Module.Finite F E]
    {R X : Scheme.{0}} (s : R ⟶ Spec (.of F)) (p : X ⟶ Spec (.of E))
    (f : scalarExtension E s ⟶ X) (hf : f ≫ p = extensionStructure E s)

local instance projection_lfp :
    LocallyOfFinitePresentation (extensionProjection E s) :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.fst s (fieldExtensionMap E)))

def trace : Br X →+ Br R :=
  (finiteFlatBrauerTrace (extensionProjection E s)).comp (brauerPullback f)

include hf in
theorem trace_constant (a : FieldBr E) :
    trace s f (brauerPullback p a) =
      brauerPullback s (finiteFlatBrauerTrace (fieldExtensionMap (K := F) E) a) := by
  rw [trace, AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply (brauerPullback f), ← brauerPullback_comp,
    hf, finiteFlatBrauerTrace_baseChange _ (IsPullback.of_hasPullback s (fieldExtensionMap E)).flip]
  rfl

def traceModulo (hf : f ≫ p = extensionStructure E s) :
    ModuloConstants p →+ ModuloConstants s :=
  QuotientAddGroup.map (Br₀ p) (Br₀ s) (trace s f) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,(trace_constant s p f hf a).symm⟩)

end
end ConjectureE.Weil
