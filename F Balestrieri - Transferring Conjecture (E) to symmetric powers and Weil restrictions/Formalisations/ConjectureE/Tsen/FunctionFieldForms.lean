import ConjectureE.Tsen.NonzeroSolutions

/-! # Clearing coefficients and bounding degrees in Tsen's argument -/

open MvPolynomial
open scoped Polynomial nonZeroDivisors
namespace ConjectureE.Tsen
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {ι k F : Type} [Field k] [Field F] [Algebra k[X] F] [IsFractionRing k[X] F]

def form (s : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → k[X]) (x : ι → k[X]) : k[X] :=
  ∑ m ∈ s, a m * ∏ i ∈ m.support, x i ^ m i

theorem form_degree (s : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → k[X]) {d : ℕ}
    (hd : ∀ m ∈ s, (∑ i ∈ m.support, m i) ≤ d) {x : ι → k[X]} {N : ℕ}
    (hx : ∀ i, (x i).natDegree ≤ N) :
    (form s a x).natDegree ≤ s.sup (fun m => (a m).natDegree) + d * N := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add (Finset.le_sup
    (f := fun m => (a m).natDegree) hm) ((Polynomial.natDegree_prod_le _ _).trans ?_))
  apply le_trans _ (Nat.mul_le_mul_right N (hd _ hm))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ =>
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hx i)))

theorem clear_form (k : Type) [Field k] [Algebra k[X] F] [IsFractionRing k[X] F]
    (P : MvPolynomial ι F) :
    ∃ (b : F) (a : (ι →₀ ℕ) → k[X]), b ≠ 0 ∧ ∀ x : ι → k[X],
      algebraMap k[X] F (form P.support a x) = b * eval (algebraMap k[X] F ∘ x) P := by
  classical
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples k[X]⁰ P.support (fun m => coeff m P)
  have hc : ∀ m ∈ P.support, ∃ a : k[X], algebraMap k[X] F a =
      algebraMap k[X] F b.val * coeff m P := fun m hm => by
    obtain ⟨a,ha⟩ := hb m hm
    exact ⟨a,ha.trans (Algebra.smul_def _ _)⟩
  choose! a ha using hc
  refine ⟨algebraMap k[X] F b.val,a,?_,fun x => ?_⟩
  · exact (map_ne_zero_iff _ (IsFractionRing.injective k[X] F)).mpr
      (nonZeroDivisors.ne_zero b.property)
  rw [form,map_sum,eval_eq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm => by simp only [map_mul,map_prod,map_pow,ha m hm,
    mul_assoc,Function.comp_apply]

/-- The degree-N ansatz, with a separate block of scalar variables for
each unknown in the function field. -/
def vector (N : ℕ) (z : ι × Fin N → k) (i : ι) : k[X] :=
  ∑ j : Fin N, Polynomial.C (z (i,j)) * Polynomial.X ^ j.val

theorem vector_degree (N : ℕ) (z : ι × Fin N → k) (i : ι) :
    (vector N z i).natDegree ≤ N := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  exact fun j _ => Polynomial.natDegree_mul_le.trans (by simp [j.isLt.le])

theorem vector_ne_zero (N : ℕ) {z : ι × Fin N → k} (hn : z ≠ 0) : vector N z ≠ 0 := by
  intro h
  apply hn
  funext ⟨i,j⟩
  have he := congrArg (fun p : k[X] => p.coeff j.val) (congrFun h i)
  simpa [vector,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,← Fin.ext_iff] using he

def scalarForm (s : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → k[X]) (N : ℕ) (t : k) :
    MvPolynomial (ι × Fin N) k :=
  ∑ m ∈ s, C ((a m).eval t) *
    ∏ i ∈ m.support, (∑ j : Fin N, X (i,j) * C (t ^ j.val)) ^ m i

theorem scalarForm_eval (s : Finset (ι →₀ ℕ)) (a : (ι →₀ ℕ) → k[X]) (N : ℕ)
    (t : k) (z : ι × Fin N → k) :
    eval z (scalarForm s a N t) = (form s a (vector N z)).eval t := by
  change _ = Polynomial.evalRingHom t _
  simp only [scalarForm,form,vector,map_sum,map_prod,map_mul,map_pow]
  simp

/-- Tsen's theorem in the one-variable rational case. It suffices that
the constant term vanish, without a homogeneity assumption. -/
theorem rational (k : Type) [Field k] [IsAlgClosed k] [Algebra k[X] F]
    [IsFractionRing k[X] F] [Fintype ι] (P : MvPolynomial ι F)
    (h0 : eval 0 P = 0) (hd : P.totalDegree < Fintype.card ι) :
    ∃ x : ι → F, x ≠ 0 ∧ eval x P = 0 := by
  classical
  obtain ⟨b,a,hb,ha⟩ := clear_form k P
  let B := P.support.sup (fun m => (a m).natDegree)
  let N := B + 2
  let M := B + P.totalDegree * N + 1
  let u : Fin M ↪ k := (Fin.valEmbedding (n := M)).trans (Infinite.natEmbedding k)
  have hc : Fintype.card (Fin M) < Fintype.card (ι × Fin N) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right N hd)
    change B + P.totalDegree * N + 1 < (P.totalDegree + 1) * N
    rw [Nat.add_mul,one_mul]
    omega
  have eq : form P.support a (vector N (0 : ι × Fin N → k)) = 0 := by
    apply IsFractionRing.injective k[X] F
    rw [ha,map_zero]
    have he : algebraMap k[X] F ∘ vector N (0 : ι × Fin N → k) = 0 := by
      funext i
      simp [vector]
    rw [he,h0,mul_zero]
  let Q := fun j : Fin M => scalarForm P.support a N (u j)
  have hQ (j : Fin M) : eval 0 (Q j) = 0 := by
    dsimp only [Q]
    rw [scalarForm_eval,eq,Polynomial.eval_zero]
  obtain ⟨z,hz,hsol⟩ := simultaneous Q hQ hc
  have H : form P.support a (vector N z) = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ u.injective
    · exact fun j => (scalarForm_eval _ _ _ _ _).symm.trans (hsol j)
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (form_degree _ _ (fun _ hm => le_totalDegree hm) (vector_degree _ _))
  refine ⟨algebraMap k[X] F ∘ vector N z,?_,(mul_eq_zero.mp ?_).resolve_left hb⟩
  · intro hn
    apply vector_ne_zero N hz
    funext i
    apply IsFractionRing.injective k[X] F
    exact (congrFun hn i).trans (map_zero _).symm
  rw [← ha,H,map_zero]

end
end ConjectureE.Tsen
