import ConjectureE.Core.LocalPairing
import ConjectureEGeometry.ChowFiniteFlatPullback
import ConjectureEGeometry.ChowFiniteFlatRealNorm
import ConjectureE.ZeroCycle.ScalarPush

/-! # Finite flat pullback on modified local Chow groups

The comparison with principal divisors transports the length-weighted
pullback. It commutes with localization, and the real pullback respects
norms from the complex base change.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ConjectureEGeometry.FlatCurvePullback
namespace ConjectureE
open ZeroCycle
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

section Flat

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (r : Y ⟶ Spec (.of k))
    (f : Y ⟶ X) [IsFinite f] [Flat f] (hf : f ≫ p = r)

namespace ZeroCycle

variable (L : Type u) [Field L] [Algebra k L]

omit [Flat f] in
theorem extend_finite : IsFinite (extendMap L r p f hf) :=
  MorphismProperty.of_isPullback (extendMap_square L r p f hf).flip inferInstance

omit [IsFinite f] in
theorem extend_flat : Flat (extendMap L r p f hf) :=
  MorphismProperty.of_isPullback (extendMap_square L r p f hf).flip inferInstance

omit [IsFinite f] [Flat f] in
theorem extend_lfp [LocallyOfFinitePresentation f] :
    LocallyOfFinitePresentation (extendMap L r p f hf) :=
  MorphismProperty.of_isPullback (extendMap_square L r p f hf).flip inferInstance

end ZeroCycle

namespace CH0

variable [CharZero k] [IsProper p] [IsProper r]

def flatPull : CH0 p →+ CH0 r :=
  (comparison r).symm.toAddMonoidHom.comp ((chowPullback f).comp (comparison p).toAddMonoidHom)

@[simp] theorem flatPull_mk (z : ZeroCycle X) :
    flatPull p r f (mk p z) = mk r (pullCycles f z) := rfl

end CH0
end Flat

section Real
variable {X Y : Scheme.{0}} (p : X ⟶ Spec (.of ℝ)) (r : Y ⟶ Spec (.of ℝ))
    [IsProper p] [IsProper r] (f : Y ⟶ X) [IsFinite f] [Flat f] (hf : f ≫ p = r)

namespace CH0.RealModified

include hf in
theorem flatPull_norms :
    norms ℂ p ≤ (norms ℂ r).comap (CH0.flatPull p r f) := by
  subst r
  rintro _ ⟨z,rfl⟩
  obtain ⟨t,ht⟩ := pullCycles_mem_norm (L := ℂ) p f z
  exact ⟨t,congrArg (mk (f ≫ p)) ht⟩

def flatPull : RealModified p →+ RealModified r :=
  QuotientAddGroup.map _ _ (CH0.flatPull p r f) (flatPull_norms p r f hf)

end CH0.RealModified
end Real

namespace Adelic

attribute [local instance] extend_finite extend_flat

variable {k : Type} [Field k] [NumberField k] {X Y : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) (r : Y ⟶ Spec (.of k)) [IsProper p] [IsProper r]
    (f : Y ⟶ X) [IsFinite f] [Flat f] (hf : f ≫ p = r)

def fullPull (v : Place k) : CH0 (over p v) →+ CH0 (over r v) :=
  CH0.flatPull _ _ (extendMap v.FieldAt r p f hf)

def localPull : ∀ v, Local p v →+ Local r v
  | .finite u => fullPull p r f hf (.finite u)
  | .real u h =>
    let v := Place.real u h
    letI : Algebra k ℝ := Place.algebraAt v
    CH0.RealModified.flatPull (over p v) (over r v)
      (extendMap v.FieldAt r p f hf) (extendMap_snd v.FieldAt r p f hf)
  | .complex _ _ => 0

theorem localPull_quotient (v : Place k) (z : CH0 (over p v)) :
    localPull p r f hf v (quotient p v z) = quotient r v (fullPull p r f hf v z) := by
  cases v <;> rfl

theorem localPull_class (v : Place k) (z : ZeroCycle (localScheme p v)) :
    localPull p r f hf v (localClass p v z) =
      localClass r v (pullCycles (extendMap v.FieldAt r p f hf) z) :=
  localPull_quotient p r f hf v (CH0.mk _ z)

end Adelic
end
end ConjectureE
