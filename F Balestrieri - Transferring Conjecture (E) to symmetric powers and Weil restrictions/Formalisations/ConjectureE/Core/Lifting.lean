import ConjectureE.Core.Pairing

/-!
# Lifting local residue classes

Use the cofinal moduli i!. The correction from i! to (i+1)! only
requires a lift modulo i+1, obtained by composing lifts at its prime factors.
-/

namespace ConjectureE

variable {M : Type*} [AddCommGroup M] {V : Type*} {L : V → Type*}
  [∀ v, AddCommGroup (L v)]

/-- Congruence descends along divisibility of moduli. -/
theorem mkQ_eq_of_dvd {m n : ℕ} (h : n ∣ m) {x y : M}
    (hxy : ModN.mkQ m x = ModN.mkQ m y) : ModN.mkQ n x = ModN.mkQ n y :=
  congrArg (reduceMap h (AddMonoidHom.id M)) hxy

/-- A sequence whose successive changes are divisible by i! determines
a compatible residue at every positive level. -/
theorem factorial_stable (a : ℕ → M)
    (step : ∀ i, ModN.mkQ i.factorial (a (i+1)) = ModN.mkQ i.factorial (a i))
    {i j : ℕ} (h : i ≤ j) :
    ModN.mkQ i.factorial (a j) = ModN.mkQ i.factorial (a i) := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ k h ih => exact (mkQ_eq_of_dvd (Nat.factorial_dvd_factorial h) (step k)).trans ih

def ModCompletion.ofFactorial (a : ℕ → M)
    (step : ∀ i, ModN.mkQ i.factorial (a (i+1)) = ModN.mkQ i.factorial (a i)) :
    ModCompletion M :=
  ⟨fun n => ModN.mkQ n (a n), by
    intro m n h
    exact mkQ_eq_of_dvd (Nat.dvd_factorial n.pos le_rfl)
      (factorial_stable a step (Nat.le_of_dvd m.pos (PNat.dvd_iff.mp h)))⟩

namespace Lifting

variable (loc : M →+ ∀ v, L v) (H : AddSubgroup (∀ v, L v))

/-- Requiring `w` to belong to the same subgroup as `z` preserves
orthogonality after division of the error. -/
def Approx (n : ℕ) : Prop :=
  ∀ z ∈ H, ∃ a : M, ∃ w ∈ H, z - loc a = n • w

theorem approx_mul {n m : ℕ} (hn : Approx loc H n) (hm : Approx loc H m) :
    Approx loc H (n * m) := by
  intro z hz
  obtain ⟨a, y, hy, ha⟩ := hn z hz
  obtain ⟨b, w, hw, hb⟩ := hm y hy
  refine ⟨a + n • b, w, hw, ?_⟩
  rw [map_add, map_nsmul, ← sub_sub, ha, ← smul_sub, hb, mul_smul]

theorem approx_all (prime : ∀ p : ℕ, Nat.Prime p → Approx loc H p)
    (n : ℕ) (hn : 0 < n) : Approx loc H n := by
  induction n using Nat.recOnMul with
  | zero => exact (lt_irrefl _ hn).elim
  | one =>
    intro z hz
    exact ⟨0, z, hz, by rw [map_zero, sub_zero, one_smul]⟩
  | prime p hp => exact prime p hp
  | mul a b ha hb =>
    exact approx_mul loc H (ha (Nat.pos_of_dvd_of_pos (dvd_mul_right a b) hn))
      (hb (Nat.pos_of_dvd_of_pos (dvd_mul_left b a) hn))

/-- Representatives at the cofinal moduli i! whose differences divide
inside H, even if the group of all local families has torsion. -/
def chain (z : ℕ → ∀ v, L v) : Prop :=
  (∀ i, z i ∈ H) ∧ ∀ i, ∃ w ∈ H, z (i+1) - z i = i.factorial • w

/-- After a lift at i!, correct it by i! times a lift of the divided error
modulo i+1. -/
theorem lift_step (prime : ∀ p : ℕ, Nat.Prime p → Approx loc H p)
    {z : ℕ → ∀ v, L v} (hz : chain H z) (i : ℕ) {a : M}
    (ha : ∃ w ∈ H, z i - loc a = i.factorial • w) :
    ∃ b : M, ModN.mkQ i.factorial b = ModN.mkQ i.factorial a ∧
      ∃ w ∈ H, z (i+1) - loc b = (i+1).factorial • w := by
  obtain ⟨x, hx, hax⟩ := ha
  obtain ⟨y, hy, hzy⟩ := hz.2 i
  obtain ⟨b, w, hw, hb⟩ := approx_all loc H prime (i+1) (Nat.succ_pos i)
    (y + x) (H.add_mem hy hx)
  refine ⟨a + i.factorial • b, (mkQ_eq_iff _ _ _).mpr ⟨b, add_sub_cancel_left _ _⟩, w, hw, ?_⟩
  rw [map_add, map_nsmul, ← sub_sub, ← sub_add_sub_cancel (z (i+1)) (z i) (loc a),
    hzy, hax, ← smul_add, ← smul_sub, hb, Nat.factorial_succ, mul_comm, mul_smul]

theorem lift_chain (prime : ∀ p : ℕ, Nat.Prime p → Approx loc H p)
    {z : ℕ → ∀ v, L v} (hz : chain H z) :
    ∃ a : ℕ → M, (∀ i, ModN.mkQ i.factorial (a (i+1)) = ModN.mkQ i.factorial (a i)) ∧
      ∀ i, ∃ w ∈ H, z i - loc (a i) = i.factorial • w := by
  let S := fun i : ℕ => {a : M // ∃ w ∈ H, z i - loc a = i.factorial • w}
  have next (i : ℕ) (a : S i) :
      ∃ b : S (i+1), ModN.mkQ i.factorial b.val = ModN.mkQ i.factorial a.val := by
    obtain ⟨b, hb, hw⟩ := lift_step loc H prime hz i a.property
    exact ⟨⟨b, hw⟩, hb⟩
  let a₀ : S 0 := ⟨0, z 0, hz.1 0, by rw [map_zero, sub_zero, Nat.factorial_zero, one_smul]⟩
  let a : ∀ i, S i := Nat.rec (motive := S) a₀ (fun i a => (next i a).choose)
  exact ⟨fun i => (a i).val, fun i => (next i (a i)).choose_spec, fun i => (a i).property⟩

/-- A family represents u modulo n at all places. -/
def Represents (u : ∀ v, ModCompletion (L v)) (n : ℕ+) (z : ∀ v, L v) : Prop :=
  ∀ v, ModN.mkQ n (z v) = (u v).val n

theorem Represents.reduce {u : ∀ v, ModCompletion (L v)} {m n : ℕ+} {z : ∀ v, L v}
    (hz : Represents u m z) (h : n ∣ m) : Represents u n z := by
  intro v
  rw [← (u v).property m n h, ← hz v]
  rfl

theorem Represents.sub {u : ∀ v, ModCompletion (L v)} {n : ℕ+} {z w : ∀ v, L v}
    (hz : Represents u n z) (hw : Represents u n w) : ∃ t, z - w = n.val • t := by
  have h (v : V) := (mkQ_eq_iff n.val _ _).mp ((hz v).trans (hw v).symm)
  choose t ht using h
  exact ⟨t, funext ht⟩

/-- If divisibility by e*n in the product implies divisibility by n
in H, one may keep the errors in H at each stage. -/
def Division (e : ℕ+) : Prop :=
  ∀ (n : ℕ+) (z : ∀ v, L v), z ∈ H → (∃ h, z = (e * n).val • h) →
    ∃ w ∈ H, z = n.val • w

theorem lift (maps : ∀ v, M →+ L v) {e : ℕ+} (div : Division H e)
    (prime : ∀ p : ℕ, Nat.Prime p → Approx (Pi.addMonoidHom maps) H p)
    (u : ∀ v, ModCompletion (L v))
    (reps : ∀ n : ℕ+, ∃ z ∈ H, Represents u n z) :
    ∃ x : ModCompletion M, completedLoc maps x = u := by
  let D : ℕ → ℕ+ := fun i => ⟨i.factorial, Nat.factorial_pos i⟩
  choose z hz hr using fun i => reps (e * D i)
  have hc : chain H z := by
    refine ⟨hz, fun i => div (D i) _ (H.sub_mem (hz (i+1)) (hz i)) ?_⟩
    have hd : D i ∣ D (i+1) := PNat.dvd_iff.mpr (Nat.factorial_dvd_factorial (Nat.le_succ i))
    exact ((hr (i+1)).reduce (mul_dvd_mul_left e hd)).sub (hr i)
  obtain ⟨a, ha, hw⟩ := lift_chain _ H prime hc
  refine ⟨ModCompletion.ofFactorial a ha, funext fun v => Subtype.ext (funext fun n => ?_)⟩
  have hd : n ∣ D n.val := PNat.dvd_iff.mpr (Nat.dvd_factorial n.pos le_rfl)
  have hr' := (hr n.val).reduce (dvd_trans hd (dvd_mul_left _ _))
  obtain ⟨w, _, he⟩ := hw n.val
  change ModN.mkQ n.val (maps v (a n.val)) = (u v).val n
  rw [← hr' v]
  exact (mkQ_eq_of_dvd (PNat.dvd_iff.mp hd)
    ((mkQ_eq_iff _ _ _).mpr ⟨w v, congrFun he v⟩)).symm

/-- Send ordinary local classes into the product of completions. -/
def residues : (∀ v, L v) →+ ∀ v, ModCompletion (L v) :=
  Pi.addMonoidHom fun v => ModCompletion.of.comp (Pi.evalAddMonoidHom L v)

variable {T : Type*} [AddCommGroup T]
variable (BM : (∀ v, ModCompletion (L v)) →+ T) (maps : ∀ v, M →+ L v)

/-- Ordinary families annihilated by the pairing. -/
def orthogonal : AddSubgroup (∀ v, L v) := (BM.comp residues).ker

theorem mem_orthogonal_iff (z : ∀ v, L v) :
    z ∈ orthogonal BM ↔ BM (residues z) = 0 := Iff.rfl

theorem approx_of_exact {e : ℕ+} (div : Division (orthogonal BM) e)
    (exactness : Function.Exact (completedLoc maps) BM) (n : ℕ+) :
    Approx (Pi.addMonoidHom maps) (orthogonal BM) n.val := by
  intro z hz
  obtain ⟨x, hx⟩ := (exactness (residues z)).mp hz
  obtain ⟨a, ha⟩ : ∃ a : M, ModN.mkQ (e*n).val a = x.val (e*n) :=
    Submodule.Quotient.mk_surjective _ _
  have hm : Pi.addMonoidHom maps a ∈ orthogonal BM :=
    (exactness _).mpr ⟨ModCompletion.of a, rfl⟩
  refine ⟨a, div n _ ((orthogonal BM).sub_mem hz hm) ?_⟩
  have rep : Represents (residues z) (e*n) (Pi.addMonoidHom maps a) := by
    intro v
    rw [← hx]
    exact congrArg (reduceMap (dvd_refl (e*n).val) (maps v)) ha
  exact Represents.sub (z := z) (fun _ => rfl) rep

/-- The prime-by-prime lifting criterion assumes division and ordinary
representatives for the given pairing. It allows infinite local groups
and infinitely many places. -/
theorem exact_iff_prime {e : ℕ+} (div : Division (orthogonal BM) e)
    (reps : ∀ u, BM u = 0 → ∀ n : ℕ+, ∃ z ∈ orthogonal BM, Represents u n z)
    (reciprocity : ∀ x, BM (completedLoc maps x) = 0) :
    Function.Exact (completedLoc maps) BM ↔
      ∀ p : ℕ, Nat.Prime p → Approx (Pi.addMonoidHom maps) (orthogonal BM) p := by
  constructor
  · intro h p hp
    exact approx_of_exact BM maps div h ⟨p, hp.pos⟩
  · intro prime
    apply Function.Exact.of_comp_of_mem_range (funext reciprocity)
    exact fun u hu => lift _ maps div prime u (reps u hu)

end Lifting
end ConjectureE
