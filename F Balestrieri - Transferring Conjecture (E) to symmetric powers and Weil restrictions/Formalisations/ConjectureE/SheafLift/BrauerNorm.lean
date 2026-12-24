import ConjectureE.SheafLift.CyclicThree
import ConjectureE.SheafLift.BrauerTestBaseChange

/-! # The local Brauer obstruction for a cyclic field extension -/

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

variable [Fintype Gal(E/K)]

theorem norm_br_zero [FiniteDimensional K E] [IsGalois K E]
    {d : Classes k E} (hd : orbitSum (act k (K := K)) (two (gm k)) d = 0)
    (b : Brauer (space K))
    (h : brauerPullback (spec (algebraMap K E)) b = br k E d) :
    Module.finrank K E • b = 0 := by
  obtain ⟨x,hx⟩ := br_surj (k := k) b
  have H : Lifts (gm k) (res _ (downTo k K E) x - d) := by
    rw [← br_zero,map_sub,downTo,br_res,hx]
    exact sub_eq_zero.mpr h
  have e := (br_zero _).mpr (lifts_orbit (galois_torsor k K E) hd H)
  rwa [map_nsmul,hx,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank] at e

variable {l L : Type} [Field l] [CharZero l] [Field L] [Algebra l L] [FiniteDimensional l L]
    [Fintype Gal(L/l)] {f : k →+* l} {a : E →+* L}

omit [FiniteDimensional k K] in
theorem norm_change (h : Above f a) (e : Gal(E/K) ≃ Gal(L/l))
    (he : ∀ g x, a (g x) = e g (a x))
    {d : Classes k E} (hd : orbitSum (act k (K := K)) (two (gm k)) d = 0) :
    orbitSum (act l (K := l)) (two (gm l)) ((change h).second d) = 0 := by
  rw [← map_zero (change h).second,← hd,orbit_apply,orbit_apply,map_sum]
  symm
  exact Fintype.sum_equiv e _ _ fun g =>
    (change_action h (g.toAlgHom.restrictScalars k)
      ((e g).toAlgHom.restrictScalars l) (he g)).second d

omit [FiniteDimensional k K] [Fintype Gal(L/l)] in
theorem norm_local [IsGalois l L] (h : Above f a) (e : Gal(E/K) ≃ Gal(L/l))
    (he : ∀ g x, a (g x) = e g (a x))
    {d : Classes k E} (hd : orbitSum (act k (K := K)) (two (gm k)) d = 0)
    (b : Brauer (space l))
    (hb : brauerPullback (spec (algebraMap l L)) b = brauerPullback (spec a) (br k E d)) :
    Module.finrank l L • b = 0 := by
  letI := Fintype.ofFinite Gal(L/l)
  exact norm_br_zero (norm_change h e he hd) b (hb.trans (br_change h d).symm)

end
end ConjectureE.SheafLift.Third
