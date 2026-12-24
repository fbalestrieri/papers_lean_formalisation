import ConjectureE.Ultra.UltraRings
import Mathlib.RingTheory.Henselian

/-! # Simple roots over an ultraproduct of local rings -/

open Filter Polynomial IsLocalRing
namespace ConjectureE.Ultra
noncomputable section

variable {ι : Type} (U : Ultrafilter ι) {R : ι → Type} [∀ i, CommRing (R i)]

theorem choose_eventually {A : ι → Type} [∀ i, Nonempty (A i)] {p : ∀ i, A i → Prop}
    (h : ∀ᶠ i in U, ∃ a : A i, p i a) :
    ∃ a : ∀ i, A i, ∀ᶠ i in U, p i (a i) := by
  classical
  let a (i : ι) := if h : ∃ t, p i t then h.choose else Classical.arbitrary (A i)
  refine ⟨a,?_⟩
  filter_upwards [h] with i hi
  rw [show a i = hi.choose from dif_pos hi]
  exact hi.choose_spec

theorem mem_maximal [∀ i, IsLocalRing (R i)] {x : ∀ i, R i} :
    mk U R x ∈ maximalIdeal (Product U R) ↔ ∀ᶠ i in U, x i ∈ maximalIdeal (R i) := by
  simp only [mem_maximalIdeal,mem_nonunits_iff,unit_iff,not_eventually,
    Ultrafilter.frequently_iff_eventually]

abbrev coord (p : Polynomial (∀ i, R i)) (i : ι) := p.map (Pi.evalRingHom R i)

theorem eval_coord (p : Polynomial (∀ i, R i)) (x : ∀ i, R i) (i : ι) :
    p.eval x i = (coord p i).eval (x i) :=
  ((eval_map _ _).trans (eval₂_at_apply (Pi.evalRingHom R i) x)).symm

theorem degree_bound (p : Polynomial (∀ i, R i)) :
    ∀ᶠ i in U, (coord p i).natDegree ≤ (p.map (mk U R)).natDegree := by
  let n := (p.map (mk U R)).natDegree
  have h : ∀ᶠ i in U, ∀ j ∈ Finset.Ioc n p.natDegree, p.coeff j i = 0 := by
    refine (Finset.eventually_all _).mpr fun j hj => (zero_iff U R).mp ?_
    rw [← coeff_map]
    exact coeff_eq_zero_of_natDegree_lt (Finset.mem_Ioc.mp hj).1
  filter_upwards [h] with i hi
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases e : j ≤ p.natDegree
  · rw [coord,coeff_map]
    exact hi j (Finset.mem_Ioc.mpr ⟨hj,e⟩)
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_map_le (lt_of_not_ge e))

theorem monic_coord (p : Polynomial (∀ i, R i)) (h : (p.map (mk U R)).Monic) :
    ∀ᶠ i in U, (coord p i).Monic := by
  have h₁ := h.coeff_natDegree
  rw [coeff_map,← map_one (mk U R),eq_iff] at h₁
  filter_upwards [degree_bound U p,h₁] with i hi he
  apply monic_of_natDegree_le_of_coeff_eq_one _ hi
  rw [coord,coeff_map]
  exact he

/-- Hensel's simple-root criterion passes to the varying local rings. -/
instance [∀ i, HenselianLocalRing (R i)] : HenselianLocalRing (Product U R) where
  is_henselian f hf x hx hd := by
    obtain ⟨p,rfl⟩ := Polynomial.map_surjective _ (onto U R) f
    obtain ⟨x,rfl⟩ := onto U R x
    rw [eval_map,eval₂_at_apply,mem_maximal] at hx
    rw [derivative_map,eval_map,eval₂_at_apply,unit_iff] at hd
    have h : ∀ᶠ i in U, ∃ a : R i, (coord p i).IsRoot a ∧ a - x i ∈ maximalIdeal (R i) := by
      filter_upwards [hx,hd,monic_coord U p hf] with i hi di mi
      rw [eval_coord] at hi di
      rw [coord,← derivative_map] at di
      obtain ⟨a,ha,ha'⟩ := HenselianLocalRing.is_henselian _ mi _ hi di
      exact ⟨a,ha,ha'⟩
    obtain ⟨y,hy⟩ := choose_eventually U h
    refine ⟨mk U R y,?_,?_⟩
    · rw [IsRoot.def,eval_map,eval₂_at_apply,zero_iff]
      filter_upwards [hy] with i hi
      rw [eval_coord]
      exact hi.1
    rw [← map_sub,mem_maximal]
    exact hy.mono fun _ hi => hi.2

end
end ConjectureE.Ultra
