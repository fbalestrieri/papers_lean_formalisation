import ConjectureE.Core.FlatPull
import ConjectureE.Brauer.BrauerPullback
import ConjectureE.Adelic.ReducedFamily
import ConjectureE.Adelic.DegreeZero

/-! # Correspondences given by finite flat diagrams

For a proper target X and a diagram V ← I → X with finite flat left
arrow, take pullback followed by pushforward. The construction respects
localization and transports the Brauer pairing by the dual trace. If
the trace is constant, every family of modified degree zero has image
orthogonal to Br(X). No avoidance of the branch locus is required.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Adelic
open ZeroCycle Brauer Lifting
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] extend_finite extend_flat extend_lfp

variable {k : Type} [Field k] [NumberField k] {X V I : Scheme.{0}}
    (s : V ⟶ Spec (.of k)) (p : X ⟶ Spec (.of k)) [IsProper s] [IsProper p]
    (v : Place k) (hv : LineAgreement v.FieldAt)

theorem localEval_push (g : V ⟶ X) [LocallyOfFiniteType g] (hg : g ≫ p = s)
    (a : Local s v) (b : Br X) :
    localEval p v hv (localPush s p g hg v a) b =
      localEval s v hv a (brauerPullback g b) := by
  obtain ⟨z,rfl⟩ := localClass_surjective s v a
  letI := LocallyOfFiniteType.jacobsonSpace (over p v)
  letI := extendMap_ft v.FieldAt s p g hg
  have he : localPush s p g hg v (localClass s v z) =
      localClass p v (ZeroCycle.push (extendMap v.FieldAt s p g hg) z) :=
    localPush_quotient s p g hg v (CH0.mk _ z)
  rw [he, localEval_cycle, localEval_cycle, eval_push,
    eval_structure_congr _ _ (extendMap_snd v.FieldAt s p g hg)]
  have eq := congrArg brauerPullback (extendMap_fst v.FieldAt s p g hg)
  rw [brauerPullback_comp, brauerPullback_comp] at eq
  exact congrArg (eval (over s v) z) (DFunLike.congr_fun eq b)

theorem localEval_pull (g : V ⟶ X) [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    (hg : g ≫ p = s) (a : Local p v) (b : Br V) :
    localEval s v hv (localPull p s g hg v a) b =
      localEval p v hv a (finiteFlatBrauerTrace g b) := by
  obtain ⟨z,rfl⟩ := localClass_surjective p v a
  rw [localPull_class, localEval_cycle, localEval_cycle,
    eval_structure_congr _ _ (extendMap_snd v.FieldAt s p g hg).symm, eval_pull,
    finiteFlatBrauerTrace_baseChange g (extendMap_square v.FieldAt s p g hg).flip]

/-- A finite locally free family over V mapping to X over k. -/
structure FlatDiagram where
  source : Scheme.{0}
  left : source ⟶ V
  right : source ⟶ X
  [finite : IsFinite left]
  [flat : Flat left]
  [lfp : LocallyOfFinitePresentation left]
  over : right ≫ p = left ≫ s

namespace FlatDiagram
attribute [instance] finite flat lfp
variable {s p} (D : FlatDiagram s p)

instance right_ft : LocallyOfFiniteType D.right := by
  haveI : LocallyOfFiniteType (D.right ≫ p) := by rw [D.over]; infer_instance
  exact locallyOfFiniteType_of_comp _ p

def atPlace (w : Place k) : Local s w →+ Local p w :=
  (localPush (D.left ≫ s) p D.right D.over w).comp (localPull s _ D.left rfl w)

def trace : Br X →+ Br V :=
  (finiteFlatBrauerTrace D.left).comp (brauerPullback D.right)

theorem evaluate (a : Local s v) (b : Br X) :
    localEval p v hv (D.atPlace v a) b = localEval s v hv a (D.trace b) := by
  rw [atPlace, AddMonoidHom.comp_apply, localEval_push, localEval_pull]
  rfl

end FlatDiagram
end
end ConjectureE.Adelic
