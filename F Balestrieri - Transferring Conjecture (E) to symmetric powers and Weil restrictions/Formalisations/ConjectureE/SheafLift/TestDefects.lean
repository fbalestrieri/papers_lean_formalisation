import ConjectureE.SheafLift.FieldTestTorsors

/-! # Factor sets for the second cohomology of a field test -/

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

abbrev Classes (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
    [FiniteDimensional k K] := Sec (two (gm k)) (test k K)

def Describes (x : Classes k K) (c : Gal(E/K) → Gal(E/K) → Eˣ) : Prop :=
  HasDefect (gm k) (act k (K := K)) (res _ (downTo k K E) x) (fun g h => unit k E (c g h))

variable {x : Classes k K} {c : Gal(E/K) → Gal(E/K) → Eˣ}
    [IsGalois K E]

theorem realize_defect (hc : Tsen.Cocycle c) : ∃ x : Classes k K, Describes x c := by
  obtain ⟨x,hx⟩ := (galois_torsor k K E).realize_defect (A := gm k) (fun g h => unit k E (c g h))
    (fun g h l => by
      rw [act,res_unit,← unit_mul,← unit_mul]
      exact congrArg (unit k E) (Units.ext (hc g h l)))
  exact ⟨x,hx⟩

theorem Describes.lifts (h : Describes x c) : Lifts (gm k) x ↔ Tsen.Split c := by
  rw [(galois_torsor k K E).boundary_iff h (pid_lift k E)]
  constructor
  · rintro ⟨y,hy⟩
    choose z hz using fun g => (unit_bijective k E).surjective (y g)
    refine ⟨z,fun g l => ?_⟩
    have H := sub_eq_iff_eq_add.mp (hy g l)
    rw [← hz,← hz,← hz,act,res_unit,add_comm,← unit_mul,← unit_mul] at H
    exact congrArg Units.val ((unit_bijective k E).injective H)
  rintro ⟨z,hz⟩
  refine ⟨fun g => unit k E (z g),fun g l => ?_⟩
  rw [sub_eq_iff_eq_add,act,res_unit,add_comm,← unit_mul,← unit_mul]
  exact congrArg (unit k E) (Units.ext (hz g l))

theorem describes_exists (x : Classes k K) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : FiniteDimensional k E)
      (_ : Algebra K E) (_ : IsScalarTower k K E) (_ : FiniteDimensional K E)
      (_ : IsGalois K E) (c : Gal(E/K) → Gal(E/K) → Eˣ), Describes x c := by
  obtain ⟨E,_,_,_,_,_,_,_,y,hy⟩ := finite_lift (last (gm k)) x
  let t := galois_torsor k K E
  obtain ⟨c,hc⟩ := has_defect_of_lift t.mul
    (z := res _ (downTo k K E) x) (fun g => by rw [res_comp,t.over]) ⟨y,hy⟩ (pid_lift k E)
  choose d hd using fun g h => (unit_bijective k E).surjective (c g h)
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,d,?_⟩
  unfold Describes
  simp_rw [hd]
  exact hc

end
end ConjectureE.SheafLift.Third
