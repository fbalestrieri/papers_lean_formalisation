import ConjectureE.SheafLift.FiniteEquality
import ConjectureE.SheafLift.InjectiveValues

/-! # Descending a finite system of triangle relations -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} {E : Level k}
    {C D : ChartAt p E} {n : ℕ}

namespace ChartAt

theorem retract_coeff (D : ChartAt p E) (n : ℕ) :
    ∃ r : Sec (mid (mu _ n)) D.V →+ Sec (mid (mu X n)) D.T,
      ∀ x, r (atTest (Injective.ι (mu _ n)) _ ((D.map n).coeff x)) =
        atTest (Injective.ι (mu X n)) D.T x := by
  let f : Sec (mu X n) D.T ⟶ Sec (mid (mu _ n)) D.V :=
    AddCommGrpCat.ofHom ((atTest (Injective.ι (mu _ n)) D.V).comp (D.map n).coeff)
  let g : Sec (mu X n) D.T ⟶ Sec (mid (mu X n)) D.T :=
    AddCommGrpCat.ofHom (atTest (Injective.ι (mu X n)) D.T)
  haveI : Mono f := (AddCommGrpCat.mono_iff_injective _).mpr
    ((atTest_injective (Injective.ι (mu _ n)) _).comp (D.injective n))
  haveI := injective_underlying (mid (mu X n))
  haveI : Injective (Sec (mid (mu X n)) D.T) :=
    injective_value (mid (mu X n)).obj D.T
  exact ⟨(Injective.factorThru g f).hom,
    fun x => ConcreteCategory.congr_hom (Injective.comp_factorThru g f) x⟩

def trial (v : Sec (mid (mu _ n)) C.V) (U : X.Etale) (l : U ⟶ C.T) :
    Sec (mid (mu X n)) U :=
  (retract_coeff (above (l ≫ C.proj)) n).choose
    (res _ (aboveArrow (l ≫ C.proj) l rfl).high v)

theorem trial_eq (v : Sec (mid (mu _ n)) C.V)
    {U : X.Etale} (s : U ⟶ baseTest p E) (l : U ⟶ C.T) (h : l ≫ C.proj = s) :
    trial (C := C) v U l =
      (retract_coeff (above s) n).choose (res _ (aboveArrow s l h).high v) := by
  subst s
  rfl

theorem trial_arrow (v : Sec (mid (mu _ n)) C.V)
    {U : X.Etale} {s : U ⟶ baseTest p E} (a : Arrow (above s) C) :
    trial (C := C) v U a.low =
      (retract_coeff (above s) n).choose (res _ a.high v) := by
  have he : a.low ≫ C.proj = s := a.level.trans (above_proj _)
  rw [trial_eq v s a.low he,show (aboveArrow s a.low he : Arrow (above s) C) = a from
    Arrow.ext_low rfl]

theorem match_triangles (C : ChartAt p E) (v : Sec (mid (mu _ n)) C.V) :
    ∃ w : Sec (mid (mu X n)) C.T, ∀ {D : ChartAt p E} (a b c : Arrow D C) (x : Sec (mu X n) D.T),
      res _ a.high v + res _ b.high v - res _ c.high v =
        atTest (Injective.ι (mu _ n)) _ ((D.map n).coeff x) →
      res _ a.low w + res _ b.low w - res _ c.low w = atTest (Injective.ι (mu X n)) _ x := by
  haveI := injective_underlying (mid (mu X n))
  obtain ⟨w,hw⟩ := adjust_three (I := (mid (mu X n)).obj) C.T (trial (C := C) v)
  refine ⟨w,fun {D} a b c x h => hw D.T a.low b.low c.low _ ?_⟩
  intro U f
  let s := f ≫ D.proj
  let l : Arrow (above s) D := aboveArrow s f rfl
  change trial v U (l.comp a).low + trial v U (l.comp b).low - trial v U (l.comp c).low =
    res _ l.low (atTest (Injective.ι (mu X n)) _ x)
  rw [trial_arrow v (l.comp a),trial_arrow v (l.comp b),trial_arrow v (l.comp c)]
  erw [← map_add,← map_sub,← natural]
  have z : res _ (l.comp a).high v + res _ (l.comp b).high v - res _ (l.comp c).high v =
      atTest (Injective.ι (mu _ n)) _ (((above s).map n).coeff (res _ l.low x)) := by
    have H := congrArg (res (mid (mu _ n)) l.high) h
    rw [map_sub,map_add,res_comp,res_comp,res_comp,← natural,← (l.square n).coeff] at H
    exact H
  rw [z]
  exact (retract_coeff (above s) n).choose_spec _

end ChartAt

end
end ConjectureE.SheafLift
