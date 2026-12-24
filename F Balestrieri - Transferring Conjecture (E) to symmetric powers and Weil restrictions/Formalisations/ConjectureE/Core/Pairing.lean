import ConjectureE.Core.Completion

/-!
# Completed localisation and evaluation at torsion classes

The local groups may differ at each place. The application to modified
Chow groups uses geometric evaluation maps, finite support and reciprocity.
-/

namespace ConjectureE

variable {M B T : Type*} [AddCommGroup M] [AddCommGroup B] [AddCommGroup T]

/-- Evaluation against a class b killed by n factors through M/nM. -/
def evalMod (e : M →+ B →+ T) {b : B} {n : ℕ+} (hb : n.val • b = 0) :
    ModN M n →+ T :=
  ModN.liftEquiv.symm ⟨e.flip b, by
    intro x
    rw [AddMonoidHom.flip_apply, ← map_nsmul, hb, map_zero]⟩

@[simp] theorem evalMod_mkQ (e : M →+ B →+ T) {b : B} {n : ℕ+}
    (hb : n.val • b = 0) (x : M) : evalMod e hb (ModN.mkQ n x) = e x b := rfl

/-- Two moduli annihilating the same class give the same evaluation.
Use a representative at the common multiple m*n. -/
theorem evalMod_independent (e : M →+ B →+ T) (u : ModCompletion M) {b : B}
    {m n : ℕ+} (hm : m.val • b = 0) (hn : n.val • b = 0) :
    evalMod e hm (u.val m) = evalMod e hn (u.val n) := by
  rw [← u.property (m * n) m (dvd_mul_right m n),
      ← u.property (m * n) n (dvd_mul_left n m)]
  exact Submodule.Quotient.induction_on _ (u.val (m * n)) fun _ => rfl

variable (e : M →+ B →+ T) (torsion : ∀ b : B, IsOfFinAddOrder b)

/-- Evaluate at the order of b. Independence lets us change to any
positive annihilating modulus, including a common one for two classes. -/
noncomputable def evalAt (u : ModCompletion M) (b : B) : T :=
  let n : ℕ+ := ⟨addOrderOf b, (torsion b).addOrderOf_pos⟩
  evalMod e (n := n) (addOrderOf_nsmul_eq_zero b) (u.val n)

theorem evalAt_eq_mod (u : ModCompletion M) {b : B} {n : ℕ+} (hb : n.val • b = 0) :
    evalAt e torsion u b = evalMod e hb (u.val n) :=
  evalMod_independent e u (m := ⟨_, (torsion b).addOrderOf_pos⟩)
    (addOrderOf_nsmul_eq_zero b) hb

theorem evalAt_add (u : ModCompletion M) (b c : B) :
    evalAt e torsion u (b + c) = evalAt e torsion u b + evalAt e torsion u c := by
  let n : ℕ+ := ⟨addOrderOf b * addOrderOf c,
    Nat.mul_pos (torsion b).addOrderOf_pos (torsion c).addOrderOf_pos⟩
  have hb : n.val • b = 0 := by
    change (addOrderOf b * addOrderOf c) • b = 0
    rw [mul_comm, mul_smul, addOrderOf_nsmul_eq_zero, smul_zero]
  have hc : n.val • c = 0 := by
    change (addOrderOf b * addOrderOf c) • c = 0
    rw [mul_smul, addOrderOf_nsmul_eq_zero, smul_zero]
  have hbc : n.val • (b + c) = 0 := by rw [nsmul_add, hb, hc, add_zero]
  rw [evalAt_eq_mod e torsion u hbc, evalAt_eq_mod e torsion u hb,
      evalAt_eq_mod e torsion u hc]
  exact Submodule.Quotient.induction_on _ (u.val n) fun x => map_add (e x) b c

/-- Extend an additive pairing to the completion in its first argument. -/
noncomputable def completedEval : ModCompletion M →+ B →+ T :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (evalAt e torsion u) (evalAt_add e torsion u))
    (by
      intro u v
      apply AddMonoidHom.ext
      intro b
      exact map_add (evalMod e (n := ⟨_, (torsion b).addOrderOf_pos⟩)
        (addOrderOf_nsmul_eq_zero b)) (u.val _) (v.val _))

variable {V : Type*} {L : V → Type*} [∀ v, AddCommGroup (L v)]

/-- The induced localisation map from the completion to the product of local completions. -/
def completedLoc (loc : ∀ v, M →+ L v) : ModCompletion M →+ (∀ v, ModCompletion (L v)) :=
  Pi.addMonoidHom fun v => ModCompletion.map (loc v)

section LocalInvariants

variable (localInv : ∀ v, L v →+ B →+ T)
  (finite : ∀ b : B, {v | ∃ x, localInv v x b ≠ 0}.Finite)

include finite in
theorem completedPairing_hasFiniteSupport (u : ∀ v, ModCompletion (L v)) (b : B) :
    Function.HasFiniteSupport (fun v => completedEval (localInv v) torsion (u v) b) := by
  apply (finite b).subset
  intro v hv
  let n : ℕ+ := ⟨addOrderOf b, (torsion b).addOrderOf_pos⟩
  obtain ⟨x, hx⟩ : ∃ x, ModN.mkQ n x = (u v).val n :=
    Submodule.Quotient.mk_surjective _ _
  change evalMod (localInv v) (n := n) (addOrderOf_nsmul_eq_zero b) ((u v).val n) ≠ 0 at hv
  rw [← hx, evalMod_mkQ] at hv
  exact ⟨x, hv⟩

/-- Sum of local evaluations, for a family of pairings with finite support
at each fixed class. The place set itself can be infinite. -/
noncomputable def sumPairing : (∀ v, ModCompletion (L v)) →+ B →+ T :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk'
    (fun b => ∑ᶠ v, completedEval (localInv v) torsion (u v) b) (by
      intro b c
      simp only [map_add]
      exact finsum_add_distrib (completedPairing_hasFiniteSupport torsion localInv finite u b)
        (completedPairing_hasFiniteSupport torsion localInv finite u c)))
    (by
      intro u w
      apply AddMonoidHom.ext
      intro b
      change ∑ᶠ v, completedEval (localInv v) torsion (u v + w v) b = _
      simp only [map_add, AddMonoidHom.add_apply]
      exact finsum_add_distrib (completedPairing_hasFiniteSupport torsion localInv finite u b)
        (completedPairing_hasFiniteSupport torsion localInv finite w b))

/-- Reciprocity on global representatives extends to the completed complex.
For a fixed b use one global representative modulo its order at every place. -/
theorem completed_reciprocity (loc : ∀ v, M →+ L v)
    (reciprocity : ∀ (x : M) (b : B), ∑ᶠ v, localInv v (loc v x) b = 0)
    (u : ModCompletion M) :
    sumPairing torsion localInv finite (completedLoc loc u) = 0 := by
  apply AddMonoidHom.ext
  intro b
  let n : ℕ+ := ⟨addOrderOf b, (torsion b).addOrderOf_pos⟩
  obtain ⟨x, hx⟩ : ∃ x, ModN.mkQ n x = u.val n := Submodule.Quotient.mk_surjective _ _
  change ∑ᶠ v, completedEval (localInv v) torsion (completedLoc loc u v) b = 0
  refine (finsum_congr ?_).trans (reciprocity x b)
  intro v
  change evalMod (localInv v) (n := n) (addOrderOf_nsmul_eq_zero b)
    (reduceMap (dvd_refl n.val) (loc v) (u.val n)) = _
  rw [← hx, reduceMap_mkQ, evalMod_mkQ]

end LocalInvariants

end ConjectureE
