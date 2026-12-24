import Mathlib.LinearAlgebra.FreeModule.ModN

/-!
# Completions modulo all positive integers

The completion is the inverse limit of M/nM with transition maps indexed
by divisibility. The groups M/nM may be infinite.
-/

namespace ConjectureE

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- At a finite level, equality of classes means divisibility of the difference. -/
theorem mkQ_eq_iff (n : ℕ) (x y : M) :
    ModN.mkQ n x = ModN.mkQ n y ↔ ∃ z : M, x - y = n • z := by
  change Submodule.Quotient.mk x = Submodule.Quotient.mk (p := (LinearMap.lsmul ℤ M n).range) y ↔ _
  rw [Submodule.Quotient.eq, LinearMap.mem_range]
  simp only [LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul, eq_comm]

/-- Apply f to representatives and reduce from modulus m to a divisor n. -/
def reduceMap {m n : ℕ} (h : n ∣ m) (f : M →+ N) : ModN M m →+ ModN N n :=
  (Submodule.mapQ (LinearMap.lsmul ℤ M m).range (LinearMap.lsmul ℤ N n).range
    f.toIntLinearMap (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨k, rfl⟩ := h
      change f ((↑(n * k) : ℤ) • x) ∈ (LinearMap.lsmul ℤ N n).range
      exact ⟨(k : ℤ) • f x, by rw [LinearMap.lsmul_apply, map_zsmul, Nat.cast_mul, mul_smul]⟩
    )).toAddMonoidHom

@[simp] theorem reduceMap_mkQ {m n : ℕ} (h : n ∣ m) (f : M →+ N) (x : M) :
    reduceMap h f (ModN.mkQ m x) = ModN.mkQ n (f x) := rfl

theorem reduceMap_comp {l m n : ℕ} (hnm : n ∣ m) (hml : m ∣ l)
    (g : N →+ P) (f : M →+ N) (x : ModN M l) :
    reduceMap hnm g (reduceMap hml f x) = reduceMap (dvd_trans hnm hml) (g.comp f) x := by
  exact Submodule.Quotient.induction_on _ x fun _ => rfl

/-- Compatible families of residue classes over the positive integers. -/
def compatible (M : Type*) [AddCommGroup M] : AddSubgroup ((n : ℕ+) → ModN M n) where
  carrier := {u | ∀ m n : ℕ+, ∀ h : n ∣ m,
    reduceMap (PNat.dvd_iff.mp h) (AddMonoidHom.id M) (u m) = u n}
  zero_mem' := by
    intro m n h
    exact map_zero _
  add_mem' := by
    intro u v hu hv m n h
    simp only [Pi.add_apply, map_add, hu m n h, hv m n h]
  neg_mem' := by
    intro u hu m n h
    simp only [Pi.neg_apply, map_neg, hu m n h]

abbrev ModCompletion (M : Type*) [AddCommGroup M] := ↥(compatible M)

namespace ModCompletion

/-- Reduction of an element at all positive levels. -/
def of : M →+ ModCompletion M :=
  (Pi.addMonoidHom fun n : ℕ+ => ModN.mkQ (G := M) n).codRestrict (compatible M)
    (fun _ _ _ _ => rfl)

/-- The map induced on completions by an additive homomorphism. -/
def map (f : M →+ N) : ModCompletion M →+ ModCompletion N :=
  let levels : ((n : ℕ+) → ModN M n) →+ ((n : ℕ+) → ModN N n) :=
    Pi.addMonoidHom fun n =>
      (reduceMap (dvd_refl n.val) f).comp (Pi.evalAddMonoidHom (fun k : ℕ+ => ModN M k) n)
  (levels.comp (compatible M).subtype).codRestrict (compatible N) (by
    intro u m n h
    change reduceMap _ _ (reduceMap (dvd_refl m.val) f (u.val m)) =
      reduceMap (dvd_refl n.val) f (u.val n)
    rw [← u.property m n h, reduceMap_comp, reduceMap_comp]
    rfl)

end ModCompletion

end ConjectureE
