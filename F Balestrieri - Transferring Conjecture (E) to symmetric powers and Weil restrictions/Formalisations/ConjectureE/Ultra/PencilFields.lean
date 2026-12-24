import ConjectureE.Ultra.PencilVariables
import ConjectureE.Ultra.TensorDifference

/-! # A generic linear section in the rational function field -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Pencil
variable {F L : Type} [Field F] [Field L] [Algebra F L]

abbrev Line (L : Type) [Field L] := FractionRing L[X]
abbrev Params (F : Type) [Field F] := FractionRing F[X][X]
abbrev embed (L : Type) [Field L] := algebraMap L[X] (Line L)
abbrev coeff (L : Type) [Field L] := algebraMap L (Line L)
abbrev slope (L : Type) [Field L] := embed L X
abbrev parameter (F : Type) [Field F] := algebraMap F[X][X] (Params F)

theorem coeff_apply (a : L) : coeff L a = embed L (C a) :=
  IsScalarTower.algebraMap_apply L L[X] (Line L) _

variable {x y : L} (h : Function.Injective (atPair F x y))

def inclusion : Params F →+* Line L :=
  IsFractionRing.lift (g := (embed L).comp (parameters F x y))
    ((IsFractionRing.injective _ _).comp (parameters_inj h))

theorem inclusion_apply (p : F[X][X]) :
    inclusion h (parameter F p) = embed L (parameters F x y p) :=
  IsFractionRing.lift_algebraMap ..

theorem inclusion_slope : inclusion h (parameter F (C X)) = slope L := by
  rw [inclusion_apply,parameters_C,Polynomial.map_X]

theorem inclusion_intercept :
    inclusion h (parameter F X) = slope L * coeff L y + coeff L x := by
  rw [inclusion_apply,parameters_X,map_add,map_mul,coeff_apply,coeff_apply]

theorem inclusion_const (a : F) :
    inclusion h (algebraMap F (Params F) a) = algebraMap F (Line L) a := by
  rw [IsScalarTower.algebraMap_apply F F[X][X] (Params F)]
  change inclusion h (parameter F (C (C a))) = _
  rw [inclusion_apply,parameters_C,Polynomial.map_C]
  exact (IsScalarTower.algebraMap_apply F L[X] (Line L) _).symm

variable [Algebra (Params F) (Line L)] (e : algebraMap (Params F) (Line L) = inclusion h)

include e in
theorem second_coordinate : Transcendental (Params F) (coeff L y) := by
  letI : Algebra F[X][X] (Line L) := ((embed L).comp (parameters F x y)).toAlgebra
  haveI : IsScalarTower F[X][X] (Params F) (Line L) := by
    refine IsScalarTower.of_algebraMap_eq (R := F[X][X]) (S := Params F) (A := Line L) ?_
    intro p
    rw [e]
    exact (inclusion_apply h p).symm
  apply (IsFractionRing.isAlgebraic_iff F[X][X] (Params F) (Line L)).not.mp
  apply transcendental_iff_injective.mpr
  intro p q hp
  apply triple_inj h
  apply IsFractionRing.injective L[X] (Line L)
  change embed L (eval₂ _ _ p) = embed L (eval₂ _ _ q)
  rw [hom_eval₂,hom_eval₂,← coeff_apply]
  exact hp

end Pencil
end
end ConjectureE.Ultra
