import ConjectureE.LocalPoints.CurveConditions

/-! # The auxiliary function and its derivative congruences -/

namespace ConjectureE.LocalPoints
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] {p : ℕ}

open Filter

open Polynomial

namespace Plane
variable [Algebra ℤ[X] R] (b : PowerBasis ℤ[X] R)

variable {A B m : ℕ}

variable {T : Type} [CommRing T] (D : Derivation ℤ R R)

omit [Algebra ℤ[X] R] in
theorem iter_sum {ι : Type} (s : Finset ι) (u : ι → R) (n : ℕ) :
    D^[n] (∑ i ∈ s, u i) = ∑ i ∈ s, D^[n] (u i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_sum]

omit [Algebra ℤ[X] R] in
theorem iter_frobenius (π : R →+* T) (hp : (p:T) = 0) (a c : R) (n : ℕ) :
    π (D^[n] (a * c^p)) = π (D^[n] a) * (π c)^p := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have e : D (a * c^p) = (D a)*c^p + (p:R) * (a*c^(p-1)*D c) := by
      rw [D.leibniz,D.leibniz_pow]
      simp only [smul_eq_mul,nsmul_eq_mul]
      ring
    rw [Function.iterate_succ_apply,e,iter_add,iter_constant D _ _ _ (D.map_natCast p),
      map_add,ih,map_mul,map_natCast,hp,zero_mul,add_zero,Function.iterate_succ_apply]

def row (c : ArrayIndex b.dim A B → ℤ) (i : Block b.dim A) :=
  combination b (fun j => c (i,j))

def auxiliary (c : ArrayIndex b.dim A B → ℤ) (p : ℕ) : R :=
  ∑ i : Block b.dim A, term b i * (row b c i)^p

theorem row_frobenius [Fact p.Prime] [CharP T p] (π : R →+* T)
    (hx : π (x R)^p = π (x R)) (c : ArrayIndex b.dim A B → ℤ) (i : Block b.dim A) :
    (π (row b c i))^p =
      ∑ j : Fin b.dim, π (base R (series (fun r => c (i,j,r)))) * (π (b.basis j))^p := by
  have he := agree_base (f := (frobenius T p).comp π) (g := π) hx
  rw [← frobenius_def,← RingHom.comp_apply]
  simp only [row,combination,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show ((frobenius T p).comp π) (base R _) = π (base R (series (fun r => c (i,j,r))))
      from DFunLike.congr_fun he _,RingHom.comp_apply,frobenius_def]

theorem auxiliary_derivatives [Fact p.Prime] [CharP T p] (π : R →+* T)
    (hx : π (x R)^p = π (x R)) (c : ArrayIndex b.dim A B → ℤ) (n : ℕ) :
    π (D^[n] (auxiliary b c p)) =
      π (∑ j, column b D c n j * (b.basis j)^p) := by
  rw [auxiliary,iter_sum,map_sum]
  simp_rw [iter_frobenius D π (CharP.cast_eq_zero T p),row_frobenius b π hx,Finset.mul_sum]
  rw [Finset.sum_comm,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [column,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul,map_pow]
  ring

theorem auxiliary_jets (hp : Nat.Prime p) {t : Fin b.dim → R}
    (ht : (b.gen^p - b.gen) * (∑ i, t i * (b.basis i)^p) ∈ fibreIdeal R p)
    {c : ArrayIndex b.dim A B → ℤ} {n : ℕ} {u : R}
    (h : ∀ j, column b D c n j = t j * u) :
    (b.gen^p - b.gen) * D^[n] (auxiliary b c p) ∈ fibreIdeal R p := by
  let I := fibreIdeal R p
  let π := Ideal.Quotient.mk I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rcases subsingleton_or_nontrivial (R ⧸ I) with hs | hs
  · exact hs.elim _ _
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr
    ((map_natCast π p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (by simp))))
  have hx : π (x R)^p = π (x R) := by
    rw [← map_pow]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.subset_span (by simp))
  have he : ∑ j, column b D c n j * (b.basis j)^p =
      (∑ i, t i * (b.basis i)^p) * u := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h]; ring
  rw [map_mul,auxiliary_derivatives b D π hx,he,← map_mul,← mul_assoc]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ ht)

theorem auxiliary_ne [IsDomain R] (con : RationalConstants D) (hs : Survives R)
    {c : ArrayIndex b.dim A B → ℤ} (hc : c ≠ 0) {w : R} (hw : w ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ¬ (p:R) ∣ w * auxiliary b c p := by
  have hu : Independent Finset.univ (fun i : Block b.dim A => w * term b i) := by
    intro a he
    simp only [mul_left_comm _ w,← Finset.mul_sum] at he
    exact term_independent b A a ((mul_eq_zero.mp he).resolve_left hw)
  simp only [auxiliary,Finset.mul_sum,← mul_assoc]
  obtain ⟨⟨i,j⟩,hne⟩ := Function.ne_iff.mp hc
  refine frobenius_independence con hs hu (row b c) (Finset.mem_univ i) ?_
  intro h
  rw [row,combination_eq] at h
  exact hne (term_independent b B _ h j (Finset.mem_univ j))

theorem auxiliary_bound [Nontrivial R] {C : ℕ}
    (mul : ∀ {a c : R} {n m : ℕ}, Bound b n a → Bound b m c → Bound b (n+m+C) (a*c))
    (c : ArrayIndex b.dim A B → ℤ) (p : ℕ) :
    Bound b (A+p*(B+C)+C) (auxiliary b c p) :=
  Bound.sum _ _ fun i _ => mul (term_bound b i) ((combination_bound b _).pow mul p)

include b in
/-- Weak Lang-Weil for the integral plane model. For every nonzero
function, the principal open it defines has a point over the prime
field at every sufficiently large prime. -/
theorem points_mod [IsDomain R] (con : RationalConstants D) (dx : D (x R) ≠ 0)
    {w : R} (hw : w ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ f : R →+* ZMod p, f w ≠ 0 := by
  obtain ⟨C,mul⟩ := mul_cost b
  obtain ⟨B,m,hB,hm⟩ := choose_order b.dim C b.dim_pos
  obtain ⟨t,ht,diag⟩ := frobenius_diagonal b
  obtain ⟨A,c,hc,h⟩ := auxiliary_coefficients b D t ht hm
  let z := D (x R) * w
  have hn : z^(loss m + m) ≠ 0 := pow_ne_zero _ (mul_ne_zero dx hw)
  obtain ⟨N,hN⟩ := bounded b (z^(loss m + m))
  filter_upwards [auxiliary_ne b D con (survives b) hc hn,eventually_gt_atTop m.factorial,
    eventually_gt_atTop (N+A+C+C)] with p hp hp' big prime
  have deg : N+(A+p*(B+C)+C)+C < m*p := by
    have H := Nat.mul_le_mul_right p (show B+C+1 ≤ m from hB)
    rw [add_mul,one_mul,mul_comm (B+C)] at H
    omega
  have low : z^(loss m + m) * auxiliary b c p ∉
      Ideal.span {(p:R),(x R^p-x R)^m} := by
    intro he
    exact hp prime (low_degree b prime (fun i =>
      (mul hN (auxiliary_bound b mul c p) i).trans_lt deg) he)
  obtain ⟨f,hf⟩ := point_of_obstruction D prime hp' (determines b)
    (show D (x R) ∣ z from dvd_mul_right _ _)
    (fun i hi => auxiliary_jets b D prime (diag p prime) (h i hi)) low
  exact ⟨f,fun he => hf (by rw [show z = _ * w from rfl,map_mul,he,mul_zero])⟩

end Plane
end
end ConjectureE.LocalPoints
