import ConjectureE.SheafLift.AdicRestriction
import ConjectureE.SheafLift.RealInvariant

/-! # Equivariance of local Brauer invariants -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option synthInstance.maxHeartbeats 35000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance high] FinitePlaces.nontriviallyNormed
variable {K E : Type} [Field K] [Field E] [NumberField E]

open NumberField IsDedekindDomain FieldCohomology
open FinitePlaces renaming Completion → CompAt

open Adelic Adelic.Arithmetic
variable [Algebra K E]

abbrev valueAt (w : Place E) := fieldInvariant (canonical E) w

theorem finite_at (w : FinitePlace E) (x : Brauer (space E)) :
    valueAt (.finite w) x =
      invAt w (brauerPullback (spec (algebraMap E (CompAt w))) x) := by
  rw [valueAt,canonical,field_value _ _ localization_coordinate,localization_coordinate]
  rw [invAt,AddEquiv.trans_apply,continuousEquiv_natural]
  rfl

theorem finite_move (g : Gal(E/K)) (w : FinitePlace E) (x : Brauer (space E)) :
    valueAt (.finite w) (brauerPullback (spec g.toAlgHom.toRingHom) x) =
      valueAt (move g (.finite w)) x := by
  let v := FinitePlaces.shift g w
  obtain ⟨a,ha,bij,ea⟩ := FinitePlaces.through_iso g w (v := v) rfl
  change _ = valueAt (.finite v) x
  rw [finite_at,finite_at,← inv_iso v w a ha bij,← AddMonoidHom.comp_apply,
    ← brauerPullback_comp,spec_comp,← AddMonoidHom.comp_apply,← brauerPullback_comp,spec_comp]
  have e : (algebraMap E (CompAt w)).comp g.toAlgHom.toRingHom =
      a.comp (algebraMap E (CompAt v)) := RingHom.ext fun t => (ea t).symm
  rw [e]

theorem complex_at (w : InfinitePlace E) (h : w.IsComplex) (x : Brauer (space E)) :
    valueAt (.complex w h) x = 0 := by
  change canonical E (.complex w h) (brauerPullback
    (spec w.embedding) x) = 0
  rw [Brauer.fieldBr_zero ℂ (brauerPullback (spec w.embedding) x),map_zero]

theorem real_at (w : InfinitePlace E) (h : w.IsReal) (x : Brauer (space E)) :
    (2 : ℕ) • valueAt (.real w h) x = 0 := by
  change (2 : ℕ) • canonical E (.real w h) (brauerPullback
    (spec (InfinitePlace.embedding_of_isReal h)) x) = 0
  rw [← map_nsmul,Brauer.real_two_smul,map_zero]

theorem value_move (g : Gal(E/K)) (w : Place E) (x : Brauer (space E)) :
    valueAt w (brauerPullback (spec g.toAlgHom.toRingHom) x) = valueAt (move g w) x := by
  cases w with
  | finite v => exact finite_move g v x
  | complex v h => rw [move,complex_at,complex_at]
  | real v h =>
    let f := g.toAlgHom.toRingHom
    change canonical E (.real v h) (brauerPullback (spec (InfinitePlace.embedding_of_isReal h))
      (brauerPullback (spec f) x)) = canonical E (.real (v.comap f) (h.comap _))
        (brauerPullback (spec (InfinitePlace.embedding_of_isReal (h.comap f))) x)
    rw [← AddMonoidHom.comp_apply (brauerPullback _) (brauerPullback _) x,← brauerPullback_comp,spec_comp,real_map g v h]
    exact at_real _ _ _ _ _

end
end ConjectureE.SheafLift.Third
