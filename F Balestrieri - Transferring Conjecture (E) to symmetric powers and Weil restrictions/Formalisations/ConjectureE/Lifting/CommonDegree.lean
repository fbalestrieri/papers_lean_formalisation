import ConjectureE.Core.Lifting

/-!
# Common degrees and division of the approximation error

After isolating the constant Brauer classes, finiteness of the quotient
gives a uniform bound for the orders of representatives. This yields
ordinary orthogonal representatives at all levels and the division lemma.
-/

namespace ConjectureE.Lifting

variable {V : Type*} {L : V → Type*} [∀ v, AddCommGroup (L v)]

theorem of_int_injective : Function.Injective (ModCompletion.of (M := ℤ)) := by
  intro x y he
  let n : ℕ+ := ⟨(x - y).natAbs + 1, Nat.succ_pos _⟩
  have hh : ModN.mkQ n.val x = ModN.mkQ n.val y :=
    congrArg (fun u : ModCompletion ℤ => u.val n) he
  obtain ⟨z, hz⟩ := (mkQ_eq_iff _ _ _).mp hh
  rw [nsmul_eq_mul] at hz
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (d := n.val) ⟨z, hz⟩ (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _))

theorem smul_mod_zero {A : Type*} [AddCommGroup A] {n m : ℕ}
    (h : n ∣ m) (x : ModN A n) : m • x = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a : A, ModN.mkQ n a = x := Submodule.Quotient.mk_surjective _ _
  rw [← map_nsmul, ← map_zero (ModN.mkQ (G := A) n)]
  obtain ⟨r, rfl⟩ := h
  exact (mkQ_eq_iff _ _ _).mpr ⟨r • a, by rw [sub_zero, mul_smul]⟩

/-- Adjust a representative to the desired integer degree without changing
its class modulo m. The reference class has any fixed positive degree I. -/
theorem adjust_degree {A : Type*} [AddCommGroup A] (deg : A →+ ℤ)
    (I m : ℕ+) (b : A) (hb : deg b = I.val) (c : A) (d : ℤ)
    (h : ModN.mkQ (m*I).val d = ModN.mkQ (m*I).val (deg c)) :
    ∃ z, ModN.mkQ m.val z = ModN.mkQ m.val c ∧ deg z = d := by
  obtain ⟨k, hk⟩ := (mkQ_eq_iff _ _ _).mp h
  refine ⟨c + m.val • (k • b), (mkQ_eq_iff _ _ _).mpr ⟨_, add_sub_cancel_left _ _⟩, ?_⟩
  rw [map_add, map_nsmul, map_zsmul, hb, zsmul_eq_mul, Int.cast_id, mul_comm k, ← nsmul_eq_mul,
    ← mul_smul, ← PNat.mul_coe, ← hk, add_sub_cancel]

/-- At finite places the target is ℤ. At real places only the parity of
the degree is defined. Complex places have no condition. -/
structure Degrees (L : V → Type*) [∀ v, AddCommGroup (L v)] where
  fin : Set V
  real : Set V
  inhabited : fin.Nonempty
  deg : ∀ v ∈ fin, L v →+ ℤ
  parity : ∀ v ∈ real, L v →+ ModN ℤ 2

namespace Degrees

variable (D : Degrees L)

def Common (z : ∀ v, L v) : Prop :=
  ∃ d : ℤ, (∀ v, ∀ h : v ∈ D.fin, D.deg v h (z v) = d) ∧
    ∀ v, ∀ h : v ∈ D.real, D.parity v h (z v) = ModN.mkQ 2 d

def CommonHat (u : ∀ v, ModCompletion (L v)) : Prop :=
  ∃ d : ModCompletion ℤ, (∀ v, ∀ h : v ∈ D.fin, ModCompletion.map (D.deg v h) (u v) = d) ∧
    ∀ v, ∀ h : v ∈ D.real, ∀ c, ModN.mkQ 2 c = (u v).val 2 → D.parity v h c = d.val 2

theorem common_of_residues {z : ∀ v, L v} (h : D.CommonHat (residues z)) : D.Common z := by
  obtain ⟨d, hf, hr⟩ := h
  obtain ⟨v₀, hv₀⟩ := D.inhabited
  refine ⟨D.deg v₀ hv₀ (z v₀), fun v hv => of_int_injective ?_, fun v hv => ?_⟩
  · exact (hf v hv).trans (hf v₀ hv₀).symm
  · rw [hr v hv (z v) rfl, ← hf v₀ hv₀]
    rfl

theorem common_div {e n : ℕ+} (he : 2 ∣ e.val) {x : ∀ v, L v}
    (h : D.Common ((e*n).val • x)) : D.Common (e.val • x) := by
  obtain ⟨_, hf, _⟩ := h
  obtain ⟨v₀, hv₀⟩ := D.inhabited
  refine ⟨e.val • D.deg v₀ hv₀ (x v₀), fun v hv => ?_, fun v hv => ?_⟩
  · simp only [Pi.smul_apply, map_nsmul]
    have hdeg := (hf v hv).trans (hf v₀ hv₀).symm
    simp only [Pi.smul_apply, map_nsmul, nsmul_eq_mul] at hdeg
    rw [Int.eq_of_mul_eq_mul_left (Int.natCast_pos.mpr (e*n).pos).ne' hdeg]
  · rw [Pi.smul_apply, map_nsmul, map_nsmul, smul_mod_zero he, smul_mod_zero he]

/-- It suffices to have a single positive degree simultaneously realised at
every finite place. Localisations of a global closed point supply one. -/
def Reference : Prop :=
  ∃ (I : ℕ+) (b : ∀ v, L v), ∀ v, ∀ h : v ∈ D.fin, D.deg v h (b v) = I.val

theorem representatives (ref : D.Reference) {u : ∀ v, ModCompletion (L v)}
    (hu : D.CommonHat u) (m : ℕ+) (hm : 2 ∣ m.val) :
    ∃ z, D.Common z ∧ Represents u m z := by
  obtain ⟨I, b, hb⟩ := ref
  obtain ⟨d, hf, hr⟩ := hu
  obtain ⟨a, ha⟩ : ∃ a : ℤ, ModN.mkQ (m*I).val a = d.val (m*I) :=
    Submodule.Quotient.mk_surjective _ _
  have per (v : V) :
      ∃ z : L v, ModN.mkQ m.val z = (u v).val m ∧ ∀ h : v ∈ D.fin, D.deg v h z = a := by
    obtain ⟨c, hc⟩ : ∃ c : L v, ModN.mkQ (m*I).val c = (u v).val (m*I) :=
      Submodule.Quotient.mk_surjective _ _
    have hc' : ModN.mkQ m.val c = (u v).val m := by
      rw [← (u v).property (m*I) m (dvd_mul_right m I), ← hc]
      rfl
    by_cases h : v ∈ D.fin
    · have hdeg : ModN.mkQ (m*I).val a = ModN.mkQ (m*I).val (D.deg v h c) := by
        rw [ha, ← hf v h]
        exact congrArg (reduceMap (dvd_refl (m*I).val) (D.deg v h)) hc.symm
      obtain ⟨z, hz, hz'⟩ := adjust_degree _ I m (b v) (hb v h) c a hdeg
      exact ⟨z, hz.trans hc', fun _ => hz'⟩
    · exact ⟨c, hc', fun h' => (h h').elim⟩
  choose z hz hz' using per
  have h2 : (2 : ℕ+) ∣ m := PNat.dvd_iff.mpr hm
  refine ⟨z, ⟨a, hz', fun v hv => ?_⟩, hz⟩
  rw [hr v hv (z v) (Represents.reduce (u := u) (z := z) hz h2 v),
    ← d.property (m*I) 2 (dvd_trans h2 (dvd_mul_right m I)), ← ha]
  rfl

theorem commonHat_residues {z : ∀ v, L v} (h : D.Common z) : D.CommonHat (residues z) := by
  obtain ⟨d, hf, hr⟩ := h
  refine ⟨ModCompletion.of d, fun v hv => ?_, fun v hv c hc => ?_⟩
  · exact congrArg ModCompletion.of (hf v hv)
  · obtain ⟨x, hx⟩ := (mkQ_eq_iff 2 c (z v)).mp hc
    have hh := congrArg (D.parity v hv) hx
    rw [map_sub, map_nsmul, smul_mod_zero (dvd_refl 2)] at hh
    exact (sub_eq_zero.mp hh).trans (hr v hv)

end Degrees

variable {B T : Type*} [AddCommGroup B] [AddCommGroup T]

/-- Every coset of the constant subgroup has a representative killed by
one fixed even integer. The entire group B need not have finite exponent. -/
theorem even_bound (torsion : ∀ b : B, IsOfFinAddOrder b) (C : AddSubgroup B)
    [Finite (B ⧸ C)] :
    ∃ e : ℕ+, 2 ∣ e.val ∧ ∀ b : B, ∃ r : B, b - r ∈ C ∧ e.val • r = 0 := by
  letI := Fintype.ofFinite (B ⧸ C)
  choose s hs using fun q : B ⧸ C => QuotientAddGroup.mk_surjective q
  let a := fun q => addOrderOf (s q)
  let N := ∏ q, a q
  have hn : N > 0 := Finset.prod_pos fun q _ => (torsion (s q)).addOrderOf_pos
  refine ⟨⟨2 * N, Nat.mul_pos (by decide) hn⟩, dvd_mul_right _ _, fun b => ?_⟩
  let q : B ⧸ C := b
  refine ⟨s q, QuotientAddGroup.eq_iff_sub_mem.mp (hs q).symm, ?_⟩
  have hd : a q ∣ N := Finset.dvd_prod_of_mem a (Finset.mem_univ q)
  obtain ⟨k, hk⟩ := dvd_trans hd (dvd_mul_left N 2)
  change (2 * N) • s q = 0
  rw [hk, mul_comm, mul_smul, show a q • s q = 0 from addOrderOf_nsmul_eq_zero _, smul_zero]

variable (torsion : ∀ b : B, IsOfFinAddOrder b)
  (inv : ∀ v, L v →+ B →+ T)
  (support : ∀ b : B, {v | ∃ x, inv v x b ≠ 0}.Finite)

local notation "BM" => sumPairing torsion inv support

theorem evaluation_rep {u : ∀ v, ModCompletion (L v)} {n : ℕ+} {z : ∀ v, L v}
    (hz : Represents u n z) {b : B} (hb : n.val • b = 0) :
    BM (residues z) b = BM u b := by
  change (∑ᶠ v, inv v (z v) b) = ∑ᶠ v, evalAt (inv v) torsion (u v) b
  apply finsum_congr
  intro v
  rw [evalAt_eq_mod (inv v) torsion (u v) hb, ← hz v, evalMod_mkQ]

theorem evaluation_multiple (z : ∀ v, L v) {e : ℕ+} {b : B} (hb : e.val • b = 0) :
    BM (residues (e.val • z)) b = 0 := by
  change (∑ᶠ v, inv v (e.val • z v) b) = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro v
  rw [map_nsmul, AddMonoidHom.smul_apply, ← map_nsmul, hb, map_zero]

variable (D : Degrees L) (C : AddSubgroup B)
  (constants : ∀ u, (∀ b ∈ C, sumPairing torsion inv support u b = 0) ↔ D.CommonHat u)

include constants in
theorem orthogonal_iff (z : ∀ v, L v) {e : ℕ+}
    (bound : ∀ b : B, ∃ r : B, b - r ∈ C ∧ e.val • r = 0) :
    z ∈ orthogonal BM ↔ D.Common z ∧ ∀ b : B, e.val • b = 0 → BM (residues z) b = 0 := by
  rw [mem_orthogonal_iff]
  constructor
  · intro h
    exact ⟨D.common_of_residues (z := z) ((constants (residues z)).mp fun b _ => by rw [h]; rfl),
      fun b _ => by rw [h]; rfl⟩
  · rintro ⟨hd, hr⟩
    have hc := (constants _).mpr (D.commonHat_residues hd)
    apply AddMonoidHom.ext
    intro b
    obtain ⟨r, hr', he⟩ := bound b
    have h := hc _ hr'
    rw [map_sub, hr r he, sub_zero] at h
    exact h

include constants in
theorem division {e : ℕ+} (he : 2 ∣ e.val)
    (bound : ∀ b : B, ∃ r : B, b - r ∈ C ∧ e.val • r = 0) :
    Division (orthogonal BM) e := by
  rintro n _ hz ⟨x, rfl⟩
  have h := (orthogonal_iff torsion inv support D C constants _ bound).mp hz
  refine ⟨e.val • x, ?_, by rw [PNat.mul_coe, mul_comm, mul_smul]⟩
  exact (orthogonal_iff torsion inv support D C constants _ bound).mpr
    ⟨D.common_div he h.1, fun _ hb => evaluation_multiple torsion inv support x hb⟩

include constants in
theorem orthogonal_reps (ref : D.Reference) {e : ℕ+} (he : 2 ∣ e.val)
    (bound : ∀ b : B, ∃ r : B, b - r ∈ C ∧ e.val • r = 0)
    (u : ∀ v, ModCompletion (L v)) (hu : BM u = 0) (n : ℕ+) :
    ∃ z ∈ orthogonal BM, Represents u n z := by
  have hd := (constants u).mp fun b _ => by rw [hu]; rfl
  obtain ⟨z, hz, hr⟩ := D.representatives ref hd (e*n)
    (dvd_trans he (dvd_mul_right e.val n.val))
  refine ⟨z, ?_, hr.reduce (dvd_mul_left n e)⟩
  apply (orthogonal_iff torsion inv support D C constants _ bound).mpr
  refine ⟨hz, fun b hb => ?_⟩
  rw [evaluation_rep torsion inv support (hr.reduce (dvd_mul_right e n)) hb, hu]
  rfl

include constants in
/-- The prime-by-prime lifting criterion for a system of local pairings.
The hypothesis `constants` gives the common-degree criterion for constant
classes. A positive reference degree and ordinary reciprocity suffice. -/
theorem exact_iff_prime_of_degrees [Finite (B ⧸ C)]
    (ref : D.Reference) {M : Type*} [AddCommGroup M] (loc : ∀ v, M →+ L v)
    (reciprocity : ∀ (x : M) (b : B), ∑ᶠ v, inv v (loc v x) b = 0) :
    Function.Exact (completedLoc loc) BM ↔
      ∀ p : ℕ, Nat.Prime p → Approx (Pi.addMonoidHom loc) (orthogonal BM) p := by
  obtain ⟨e, he, bound⟩ := even_bound torsion C
  exact exact_iff_prime BM loc
    (division torsion inv support D C constants he bound)
    (orthogonal_reps torsion inv support D C constants ref he bound)
    (completed_reciprocity torsion inv support loc reciprocity)

end ConjectureE.Lifting
