import ConjectureE.GeometricCohomology.Jets.RootSelection

/-! # From a local selection of roots to a polynomial factorization -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter Polynomial
namespace Analytification.Connected

variable {m n d r : ℕ}

variable {P : Polynomial (PolyVec n)} {g : PolyVec n} {s : Set (Vec n × ℂ)}

theorem interpolate_family (Q : Vec n → ℂ[X]) (hd : ∀ x, (Q x).natDegree ≤ d)
    (g : PolyVec n)
    (h : ∀ w : ℂ, ∃ R : PolyVec n, ∀ x,
      MvPolynomial.eval x R = MvPolynomial.eval x g ^ 2 * eval w (Q x)) :
    ∃ T : Polynomial (PolyVec n), ∀ x,
      specialized T x = C (MvPolynomial.eval x g ^ 2) * Q x := by
  choose R hR using fun i => h (node i)
  refine ⟨∑ i ∈ Finset.range (d+1), C (R i) * (weight d i).map MvPolynomial.C,fun x => ?_⟩
  have he : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℂ :=
    RingHom.ext fun a => MvPolynomial.eval_C a
  have H := Lagrange.eq_interpolate_of_eval_eq (s := Finset.range (d+1))
    (v := node) (f := Q x) (fun i => eval (node i) (Q x))
    ((Nat.cast_injective (R := ℂ)).injOn) (by
      apply lt_of_le_of_lt degree_le_natDegree
      rw [Finset.card_range]
      exact_mod_cast Nat.lt_succ_of_le (hd x)) (fun _ _ => rfl)
  conv_rhs => rw [H,Lagrange.interpolate_apply,Finset.mul_sum]
  simp only [specialized,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_map,he,Polynomial.map_id,hR,
    map_mul,mul_assoc,weight]

theorem part_polynomial (h : P.Monic)
    (hs : ∀ x, MvPolynomial.eval x g ≠ 0 → (specialized P x).Separable)
    (hl : ∀ x, MvPolynomial.eval x g ≠ 0 → LocalSelection P s x) :
    ∃ T : Polynomial (PolyVec n), ∀ x,
      specialized T x = C (MvPolynomial.eval x g ^ 2) * part P s x :=
  interpolate_family _ (fun _ => part_degree h s) _ fun w =>
    clear_polynomial g (fun x hx => part_analytic h (hs x hx) (hl x hx) w)
      (part_growth h s w)

theorem specialized_ext {Q : Polynomial (PolyVec n)}
    (h : ∀ x, specialized P x = specialized Q x) : P = Q := by
  ext i : 1
  apply MvPolynomial.funext
  intro x
  simpa only [specialized,coeff_map] using congrArg (fun p => coeff p i) (h x)

theorem part_factor (h : P.Monic)
    (hs : ∀ x, MvPolynomial.eval x g ≠ 0 → (specialized P x).Separable)
    {T U : Polynomial (PolyVec n)}
    (ht : ∀ x, specialized T x = C (MvPolynomial.eval x g ^ 2) * part P s x)
    (hu : ∀ x, specialized U x = C (MvPolynomial.eval x g ^ 2) * part P sᶜ x) :
    T * U = P * C (g ^ 4) := by
  apply specialized_ext
  intro x
  rw [specialized,specialized,Polynomial.map_mul,Polynomial.map_mul,map_C,
    _root_.map_pow]
  change specialized T x * specialized U x = specialized P x * C (MvPolynomial.eval x g ^ 4)
  rw [ht,hu]
  by_cases hx : MvPolynomial.eval x g = 0
  · simp [hx]
  rw [_root_.map_pow,_root_.map_pow,← part_mul h (hs x hx) s]
  ring

theorem selected_of_dvd (h : P.Monic) {T : Polynomial (PolyVec n)}
    (ht : ∀ x, specialized T x = C (MvPolynomial.eval x g ^ 2) * part P s x)
    (hd : P ∣ T) (x : Vec n) (hx : MvPolynomial.eval x g ≠ 0)
    (z : ℂ) (hz : evaluate P (x,z) = 0) : (x,z) ∈ s := by
  obtain ⟨Q,hQ⟩ := hd
  have he : eval z (specialized T x) = 0 := by
    rw [specialized,hQ,Polynomial.map_mul,eval_mul,eval_map]
    exact mul_eq_zero_of_left hz _
  rw [ht,eval_mul,eval_C] at he
  exact ((part_zero h s).mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx))).2

/-- A nonempty union of sheets that is open and closed over the
complement of the discriminant consists of all sheets. -/
theorem selected_all (h : P.Monic) (hp : Prime P)
    (hs : ∀ x, MvPolynomial.eval x g ≠ 0 → (specialized P x).Separable)
    (hl : ∀ x, MvPolynomial.eval x g ≠ 0 → LocalSelection P s x)
    {x : Vec n} {z : ℂ} (hx : MvPolynomial.eval x g ≠ 0)
    (hz : evaluate P (x,z) = 0) (hm : (x,z) ∈ s) :
    ∀ y, MvPolynomial.eval y g ≠ 0 → ∀ w, evaluate P (y,w) = 0 → (y,w) ∈ s := by
  obtain ⟨T,ht⟩ := part_polynomial h hs hl
  obtain ⟨U,hu⟩ := part_polynomial h hs (fun x hx => (hl x hx).compl)
  rcases hp.dvd_or_dvd (show P ∣ T * U from ⟨_,part_factor h hs ht hu⟩) with hd|hd
  · exact selected_of_dvd h ht hd
  · exact False.elim (selected_of_dvd h hu hd x hx z hz hm)

end Analytification.Connected

end
end ConjectureE.GeometricCohomology.Jet
