import Transfer.Primary
import ConjectureE.Adelic.PrimeCriterion
import ConjectureE.Core.ConstantTorsion

/-! # Torsion representatives and the single-level test for primary surjectivity -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer
open SheafLift Adelic Adelic.Arithmetic Brauer Lifting
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {k L : Type} [Field k] [Field L] [Algebra k L] {X : Scheme.{0}} (p : X ⟶ space k) {n : ℕ}

private theorem fraction_root (hn : 0 < n) (x : QModZ) : ∃ y : QModZ, n • y = x := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨↑(r / (n : ℚ)),?_⟩
  rw [← QuotientAddGroup.mk_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Without adelic points, the factor two removes the real-place obstruction
to dividing a constant. This gives a uniform Kummer modulus for all L. -/
theorem torsion_representative_twice [NumberField k] [IsProper p] (hn : 0 < n)
    (c : ModuloConstants p) (hc : n • c = 0) :
    ∃ b : Br X, (2*n) • b = 0 ∧ modConstants p b = c := by
  classical
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (Br₀ p) c
  have h : modConstants p (n • b) = 0 := (map_nsmul _ n b).trans hc
  obtain ⟨a,ha⟩ := (mem_Br₀ _ _).mp ((QuotientAddGroup.eq_zero_iff _).mp h)
  let I := fieldInvariant (canonical k)
  choose r hr using fun v => fraction_root (Nat.mul_pos (by decide : 0 < 2) hn) (I v (2 • a))
  have hd : ∃ d : FieldBr k, (2*n) • d = 2 • a := by
    refine (field_sequence p).divides (2 • a) (2*n) (fun v => if v.isFin then r v else 0) ?_ ?_ ?_
    · intro v hv
      have hf : ¬v.isFin := fun hf => (field_sequence p).separate v hf hv
      simp only [if_neg hf,smul_zero]
    · intro v hf _
      exact if_neg hf
    intro v
    dsimp only
    cases v with
    | finite v =>
      rw [if_pos (show (Place.finite v).isFin from trivial)]
      exact hr _
    | real v h =>
      rw [if_neg (by exact id : ¬(Place.real v h).isFin),smul_zero]
      rw [fieldInvariant,AddMonoidHom.comp_apply,map_nsmul,real_two_smul,map_zero]
    | complex v h =>
      rw [if_neg (by exact id : ¬(Place.complex v h).isFin),smul_zero]
      letI := Place.algebraAt (Place.complex v h)
      have hz : brauerPullback (ZeroCycle.toBase k (Place.complex v h).FieldAt) (2 • a) = 0 :=
        (fieldBr_subsingleton ℂ).elim _ _
      rw [fieldInvariant,AddMonoidHom.comp_apply,hz,map_zero]
  obtain ⟨d,hd⟩ := hd
  refine ⟨b - brauerPullback p d,?_,?_⟩
  · rw [nsmul_sub,← map_nsmul,hd,map_nsmul,ha,mul_smul,sub_self]
  · rw [map_sub,show modConstants p (brauerPullback p d) = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨d,rfl⟩,sub_zero]
    rfl

section Primary
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite A]
    (f : A →+ B) (P : Finset ℕ)

omit [Finite A] in
/-- Descending classes killed by a single modulus suffices. Once the exponent
times the product of the primes kills a class, its descent kills it by the
exponent alone. Iterate this implication for all higher powers. -/
theorem range_primary_of_level
    (test : ∀ x : B, (Nat.card A * P.prod id) • x = 0 → x ∈ f.range)
    (x : B) (hx : Primary P x) : x ∈ f.range := by
  obtain ⟨r,hr⟩ := hx
  induction r generalizing x with
  | zero =>
    rw [pow_zero,one_smul] at hr
    exact hr.symm ▸ f.range.zero_mem
  | succ r ih =>
    rw [pow_succ,mul_smul] at hr
    obtain ⟨y,hy⟩ := ih _ hr
    apply test
    rw [mul_smul,← hy,← map_nsmul,card_nsmul_eq_zero',map_zero]

/-- The preimage can itself be chosen primary. Multiplication by a
power of the prime product acts periodically on the tail of each orbit. -/
theorem primary_preimage_of_range (x : B) (hx : Primary P x) (h : x ∈ f.range) :
    ∃ a : A, Primary P a ∧ f a = x := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨r,hr⟩ := hx
  let d := P.prod id ^ r
  have hd : d • f a = 0 := hr
  obtain ⟨i,j,hij,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun i : ℕ => d^i • a) (fun _ => Set.mem_univ _)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_lt hij
  refine ⟨a - d^(t+1) • a,⟨r*i,?_⟩,?_⟩
  · rw [pow_mul,nsmul_sub,← mul_smul,← pow_add]
    apply sub_eq_zero.mpr
    exact he
  rw [map_sub,map_nsmul,pow_succ,mul_smul,hd,smul_zero,sub_zero]

end Primary
end
end ConjectureE.Transfer
