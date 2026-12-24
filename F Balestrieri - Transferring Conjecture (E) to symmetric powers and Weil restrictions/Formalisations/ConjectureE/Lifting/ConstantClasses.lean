import ConjectureE.Lifting.CommonDegree

/-!
# Constant classes and the ground-field exact sequence

The abstract inputs are the exact sequence of local invariants for the
ground field and the formula for evaluating constant classes. We derive
the common-degree criterion for completed families, including parity at
real places, and then the prime criterion for exactness.
-/

namespace ConjectureE.Lifting

abbrev QModZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

variable {V A B : Type*} {L : V → Type*} [∀ v, AddCommGroup (L v)]
  [AddCommGroup A] [AddCommGroup B]

/-- The invariant 1/n modulo ℤ has order n. -/
theorem order_unitFraction (n : ℕ+) :
    addOrderOf (↑((1 : ℚ) / n.val) : QModZ) = n.val := by
  have hn : (n.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.pos.ne'
  have test (m : ℕ) :
      m • (↑((1 : ℚ) / n.val) : QModZ) = 0 ↔ n.val ∣ m := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    rw [← Int.natCast_dvd_natCast]
    constructor
    · rintro ⟨k, hk⟩
      rw [zsmul_eq_mul, mul_one, eq_div_iff hn, mul_comm] at hk
      refine ⟨k, ?_⟩
      exact_mod_cast hk.symm
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul, mul_one, eq_div_iff hn, mul_comm]
      exact_mod_cast hk.symm
  exact Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((test _).mpr (dvd_refl _)))
    ((test _).mp (addOrderOf_nsmul_eq_zero _))

theorem sum_two {T : Type*} [AddCommGroup T] {v w : V} (hne : v ≠ w)
    (f : V → T) (h : ∀ i, i ≠ v → i ≠ w → f i = 0) : ∑ᶠ i, f i = f v + f w := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := {v, w}), Finset.sum_pair hne]
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  by_contra! h'
  exact hi (h i h'.1 h'.2)

/-- Exactness of the ground-field Brauer sequence at the direct sum,
expressed using finitely supported functions satisfying the restrictions
at the Archimedean places. -/
structure FieldSequence (D : Degrees L) (I : V → A →+ QModZ) : Prop where
  separate : ∀ v ∈ D.fin, v ∉ D.real
  support : ∀ a, Function.HasFiniteSupport (fun v => I v a)
  injective : ∀ a, (∀ v, I v a = 0) → a = 0
  reciprocity : ∀ a, ∑ᶠ v, I v a = 0
  exact : ∀ f : V → QModZ, Function.HasFiniteSupport f →
    (∀ v ∈ D.real, (2 : ℕ) • f v = 0) →
    (∀ v, v ∉ D.fin → v ∉ D.real → f v = 0) →
    (∑ᶠ v, f v) = 0 → ∃ a : A, ∀ v, I v a = f v

variable {D : Degrees L} {I : V → A →+ QModZ}

theorem FieldSequence.pair (H : FieldSequence D I) {v w : V} (hw : w ∈ D.fin)
    (hne : v ≠ w) (n : ℕ+) (hv : v ∈ D.fin ∨ v ∈ D.real ∧ n = 2) :
    ∃ a : A, n.val • a = 0 ∧ addOrderOf (I v a) = n.val ∧ I w a = -I v a ∧
      ∀ j, j ≠ v → j ≠ w → I j a = 0 := by
  classical
  let t : QModZ := ↑((1 : ℚ) / n.val)
  have ht : addOrderOf t = n.val := order_unitFraction n
  have ht0 : n.val • t = 0 := ht ▸ addOrderOf_nsmul_eq_zero t
  let f : V → QModZ := fun i => if i = v then t else if i = w then -t else 0
  have hfv : f v = t := if_pos rfl
  have hfw : f w = -t := by simp [f, hne.symm]
  have hz (i : V) (hi : i ≠ v) (hi' : i ≠ w) : f i = 0 := by simp [f, hi, hi']
  have hs : Function.HasFiniteSupport f := by
    apply (Set.finite_singleton w |>.insert v).subset
    intro i hi
    by_cases h : i = v
    · exact Or.inl h
    · exact Or.inr (show i = w from by_contra fun h' => hi (hz i h h'))
  have hr (i : V) (hi : i ∈ D.real) : (2 : ℕ) • f i = 0 := by
    by_cases h : i = v
    · subst i
      rw [hfv]
      rcases hv with hf | ⟨_, hn⟩
      · exact (H.separate _ hf hi).elim
      · rw [hn] at ht0
        exact ht0
    · have h' : i ≠ w := fun e => H.separate _ hw (e ▸ hi)
      rw [hz i h h', smul_zero]
  have hc (i : V) (hf : i ∉ D.fin) (hnr : i ∉ D.real) : f i = 0 := by
    apply hz i _ (fun h => hf (h.symm ▸ hw))
    rintro rfl
    exact hv.elim hf fun h => hnr h.1
  obtain ⟨a, ha⟩ := H.exact f hs hr hc (by rw [sum_two hne f hz, hfv, hfw, add_neg_cancel])
  refine ⟨a, H.injective _ ?_, by rw [ha, hfv, ht], by rw [ha, ha, hfw, hfv],
    fun j hj hj' => (ha j).trans (hz j hj hj')⟩
  intro i
  rw [map_nsmul, ha]
  by_cases h : i = v
  · rw [h, hfv, ht0]
  by_cases h' : i = w
  · rw [h', hfw, smul_neg, ht0, neg_zero]
  rw [hz i h h', smul_zero]

/-- An integer lifting the appropriate local degree. At a complex place
every integer is a lift, forcing the constant evaluation there to be zero. -/
def Degrees.Lifts (D : Degrees L) (v : V) (x : L v) (d : ℤ) : Prop :=
  (∀ h : v ∈ D.fin, D.deg v h x = d) ∧ (∀ h : v ∈ D.real, D.parity v h x = ModN.mkQ 2 d)

theorem FieldSequence.degree_lift (H : FieldSequence D I) (v : V) (x : L v) :
    ∃ d : ℤ, D.Lifts v x d := by
  by_cases hv : v ∈ D.fin
  · exact ⟨D.deg v hv x, fun _ => rfl, fun h => (H.separate v hv h).elim⟩
  by_cases hr : v ∈ D.real
  · obtain ⟨d, hd⟩ : ∃ d : ℤ, ModN.mkQ 2 d = D.parity v hr x :=
      Submodule.Quotient.mk_surjective _ _
    exact ⟨d, fun h => (hv h).elim, fun _ => hd.symm⟩
  exact ⟨0, fun h => (hv h).elim, fun h => (hr h).elim⟩

variable (torsion : ∀ b : B, IsOfFinAddOrder b)
  (inv : ∀ v, L v →+ B →+ QModZ)
  (support : ∀ b : B, {v | ∃ x, inv v x b ≠ 0}.Finite)
  (co : A →+ B)
  (H : FieldSequence D I)
  (formula : ∀ v x d, D.Lifts v x d → ∀ a, inv v x (co a) = d • I v a)

local notation "BM" => sumPairing torsion inv support

include H formula in
theorem test_degrees {u : ∀ v, ModCompletion (L v)}
    (hu : ∀ b ∈ co.range, BM u b = 0)
    {v w : V} (hw : w ∈ D.fin) (hne : v ≠ w)
    (n : ℕ+) (hv : v ∈ D.fin ∨ v ∈ D.real ∧ n = 2)
    {z : ∀ v, L v} (hz : Represents u n z)
    {d : ℤ} (hd : D.Lifts v (z v) d) :
    ModN.mkQ n.val d = ModN.mkQ n.val (D.deg w hw (z w)) := by
  obtain ⟨a, ha, ho, hw', hzero⟩ := H.pair hw hne n hv
  have ha' : n.val • co a = 0 := by rw [← map_nsmul, ha, map_zero]
  have orth := (evaluation_rep torsion inv support hz ha').trans (hu (co a) ⟨a, rfl⟩)
  change ∑ᶠ i, inv i (z i) (co a) = 0 at orth
  have hzero' (i : V) (hi : i ≠ v) (hi' : i ≠ w) : inv i (z i) (co a) = 0 := by
    obtain ⟨m, hm⟩ := H.degree_lift i (z i)
    rw [formula _ _ m hm, hzero _ hi hi', smul_zero]
  have hl : D.Lifts w (z w) (D.deg w hw (z w)) :=
    ⟨fun _ => rfl, fun h => (H.separate w hw h).elim⟩
  rw [sum_two hne _ hzero', formula _ _ d hd, formula _ _ _ hl,
    hw', smul_neg, ← sub_eq_add_neg, ← sub_smul] at orth
  have hdiv := addOrderOf_dvd_iff_zsmul_eq_zero.mpr orth
  rw [ho] at hdiv
  obtain ⟨k, hk⟩ := hdiv
  exact (mkQ_eq_iff _ _ _).mpr ⟨k, by rw [nsmul_eq_mul, hk]⟩

theorem exists_rep (u : ∀ v, ModCompletion (L v)) (n : ℕ+) :
    ∃ z, Represents u n z := by
  have h (v : V) : ∃ c : L v, ModN.mkQ n.val c = (u v).val n :=
    Submodule.Quotient.mk_surjective _ _
  choose z hz using h
  exact ⟨z, hz⟩

include H formula in
theorem common_of_constants (u : ∀ v, ModCompletion (L v))
    (hu : ∀ b ∈ co.range, BM u b = 0) : D.CommonHat u := by
  obtain ⟨w, hw⟩ := D.inhabited
  refine ⟨ModCompletion.map (D.deg w hw) (u w), fun v hv => ?_, fun v hv c hc => ?_⟩
  · by_cases h : v = w
    · subst v
      rfl
    apply Subtype.ext
    funext n
    obtain ⟨z, hz⟩ := exists_rep u n
    have hd : D.Lifts v (z v) (D.deg v hv (z v)) :=
      ⟨fun _ => rfl, fun hr => (H.separate _ hv hr).elim⟩
    change reduceMap (dvd_refl n.val) (D.deg v hv) ((u v).val n) =
      reduceMap (dvd_refl n.val) (D.deg w hw) ((u w).val n)
    rw [← hz v, ← hz w]
    exact test_degrees torsion inv support co H formula hu hw h n (Or.inl hv) hz hd
  · have h : v ≠ w := fun he => H.separate _ hw (he ▸ hv)
    obtain ⟨z, hz⟩ := exists_rep u 2
    obtain ⟨d, hd⟩ := H.degree_lift v (z v)
    have he := test_degrees torsion inv support co H formula hu hw h 2 (Or.inr ⟨hv, rfl⟩) hz hd
    have hpar : D.parity v hv c = D.parity v hv (z v) := by
      obtain ⟨k, hk⟩ := (mkQ_eq_iff 2 c (z v)).mp (hc.trans (hz v).symm)
      have hh := congrArg (D.parity v hv) hk
      rw [map_sub, map_nsmul, smul_mod_zero (dvd_refl 2)] at hh
      exact sub_eq_zero.mp hh
    change D.parity v hv c = reduceMap (dvd_refl 2) (D.deg w hw) ((u w).val 2)
    rw [hpar, hd.2 hv, ← hz w]
    exact he

include H formula in
theorem constants_of_common (ref : D.Reference) (u : ∀ v, ModCompletion (L v))
    (hu : D.CommonHat u) : ∀ b ∈ co.range, BM u b = 0 := by
  rintro _ ⟨a, rfl⟩
  let m : ℕ+ := ⟨addOrderOf (co a), (torsion (co a)).addOrderOf_pos⟩
  have he : (2*m).val • co a = 0 := by
    rw [PNat.mul_coe, mul_smul, show m.val • co a = 0 from addOrderOf_nsmul_eq_zero _, smul_zero]
  obtain ⟨z, ⟨d, hf, hr⟩, hz⟩ := D.representatives ref hu (2*m) (dvd_mul_right 2 m.val)
  rw [← evaluation_rep torsion inv support hz he]
  change ∑ᶠ v, inv v (z v) (co a) = 0
  calc
    _ = ∑ᶠ v, d • I v a := finsum_congr fun v =>
      formula _ _ d ⟨hf v, hr v⟩ a
    _ = 0 := by rw [← smul_finsum' d (H.support a), H.reciprocity, smul_zero]

include H formula in
theorem constants_iff (ref : D.Reference) (u : ∀ v, ModCompletion (L v)) :
    (∀ b ∈ co.range, BM u b = 0) ↔ D.CommonHat u :=
  ⟨common_of_constants torsion inv support co H formula u,
    constants_of_common torsion inv support co H formula ref u⟩

include H formula in
/-- The prime-by-prime lifting criterion from the ground-field exact
sequence and the evaluation formula for constant classes. -/
theorem exact_iff_prime_of_fieldSequence [Finite (B ⧸ co.range)]
    (ref : D.Reference) {M : Type*} [AddCommGroup M] (loc : ∀ v, M →+ L v)
    (reciprocity : ∀ (x : M) (b : B), ∑ᶠ v, inv v (loc v x) b = 0) :
    Function.Exact (completedLoc loc) BM ↔
      ∀ p : ℕ, Nat.Prime p → Approx (Pi.addMonoidHom loc) (orthogonal BM) p :=
  exact_iff_prime_of_degrees torsion inv support D co.range
    (constants_iff torsion inv support co H formula ref) ref loc reciprocity

end ConjectureE.Lifting
