import ConjectureE.SheafLift.BrauerTestRestriction

/-! # Field tests after an arbitrary change of ground field -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] inverse_additive inverse_left
variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E]

attribute [local instance] separable_etale
variable [Algebra k K] [FiniteDimensional k K] [Algebra k E] [FiniteDimensional k E]
    [Algebra K E] [IsScalarTower k K E]

variable {l L F : Type} [Field l] [CharZero l] [Field L] [Field F]
    [Algebra l L] [FiniteDimensional l L]
    [Algebra l F] [FiniteDimensional l F]

def Above (f : k →+* l) (a : K →+* L) : Prop :=
  ∀ x, a (algebraMap k K x) = algebraMap l L (f x)

theorem Above.spec_eq {f : k →+* l} {a : K →+* L} (h : Above f a) :
    spec a ≫ (test k K).hom = (test l L).hom ≫ spec f := by
  change _ ≫ spec (algebraMap k K) = spec (algebraMap l L) ≫ _
  rw [spec_comp,spec_comp]
  exact congrArg spec (RingHom.ext h)

variable {f : k →+* l} {a : K →+* L} {b : E →+* F}

abbrev change (h : Above f a) : ChainMap (gm k) (test k K) (gm l) (test l L) :=
  ChainMap.fromPull (spec f) (inverseImageUnits _) (spec a) h.spec_eq

omit [Algebra K E] [IsScalarTower k K E] in
theorem change_square (h : Above f a) (h' : Above f b) (i : K →ₐ[k] E) (j : L →ₐ[l] F)
    (e : ∀ t, b (i t) = j (a t)) :
    (change h').Square (change h) (arrow i) (arrow j) := by
  apply ChainMap.square
  change spec b ≫ spec i.toRingHom = spec j.toRingHom ≫ spec a
  rw [spec_comp,spec_comp]
  exact congrArg spec (RingHom.ext e)

theorem change_unit (h : Above f a) (u : Kˣ) :
    (change h).coeff (unit k K u) = unit l L (Units.map a.toMonoidHom u) :=
  pull_unit _ _ _ _

omit [Algebra K E] [IsScalarTower k K E] in
theorem change_action (h : Above f a) (i : K →ₐ[k] K) (j : L →ₐ[l] L)
    (e : ∀ t, a (i t) = j (a t)) :
    (change h).Square (change h) (arrow i) (arrow j) :=
  change_square h h i j e

theorem br_change (h : Above f a) (x : Classes k K) :
    br l L ((change h).second x) = brauerPullback (spec a) (br k K x) := by
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap l L).injective
  obtain ⟨E,_,_,_,_,_,_,_,c,hc⟩ := describes_exists x
  obtain ⟨F,i,φ,hi,e⟩ := over_extension E a
  haveI : FiniteDimensional l F := Module.Finite.trans L _
  have h' : Above f i := fun t => by
    rw [IsScalarTower.algebraMap_apply k K E,hi,h t,← IsScalarTower.algebraMap_apply]
  have H := push_defect (HasDefect.reindex hc φ) (change h')
    (s := act l (K := L)) (fun g => change_action h' _ _ (e g))
  have hs : (change h').Square (change h) (downTo k K E) (downTo l L F) :=
    change_square h h' _ _ hi
  simp_rw [hs.second,change_unit] at H
  have he : Describes ((change h).second x)
      (fun g j => Units.map i.toMonoidHom (c (φ g) (φ j))) := H
  exact Subtype.ext (he.field.unique (hc.field.baseChange a i φ hi e))

end
end ConjectureE.SheafLift.Third
