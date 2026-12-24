import ConjectureE.EtaleLine.EtaleDerivative
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-! # A pole bound for two reciprocal affine charts -/

open Polynomial
namespace ConjectureE.EtaleLine
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R B C W : Type} [CommRing R] [CommRing B] [CommRing C] [CommRing W]
variable [Algebra R[X] B] [Algebra R B]
    [Algebra R W] (f : B →ₐ[R] W) (φ : B →ₗ[R[X]] R[X])

/-- The order of the pole, tested against an affine linear functional.
The common chart is the localization by the first parameter. -/
def Pole (n : ℕ) (z : W) : Prop :=
  ∃ (m : ℕ) (b : B), f (coord R B)^m * z = f b ∧ (φ b).natDegree ≤ n + m

theorem pole_exists (hf : @IsLocalization.Away _ _ (coord R B) W _ f.toRingHom.toAlgebra)
    (z : W) : ∃ n, Pole f φ n z := by
  letI := f.toRingHom.toAlgebra
  obtain ⟨m,b,he⟩ := IsLocalization.Away.surj (coord R B) z
  exact ⟨_,m,b,(mul_comm _ _).trans he, Nat.le_add_right _ _⟩

omit [Algebra R B] in
theorem linear_coord (b : B) (n : ℕ) :
    φ (coord R B ^ n * b) = X ^ n * φ b := by
  rw [coord, ← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul]

omit [Algebra R B] in
theorem linear_coord_le (b : B) (n : ℕ) :
    (φ (coord R B ^ n * b)).natDegree ≤ n + (φ b).natDegree := by
  rw [linear_coord]
  exact natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_X_pow_le _) _)

namespace Pole

variable {f φ} {n : ℕ} {a b : W}

theorem mono (ha : Pole f φ n a) {m : ℕ} (h : n ≤ m) : Pole f φ m a := by
  obtain ⟨i,u,he,hu⟩ := ha
  exact ⟨i,u,he,hu.trans (Nat.add_le_add_right h _)⟩

theorem zero : Pole f φ n 0 :=
  ⟨0,0,by simp, by simp⟩

theorem add (ha : Pole f φ n a) (hb : Pole f φ n b) : Pole f φ n (a+b) := by
  obtain ⟨i,u,hu,du⟩ := ha
  obtain ⟨j,v,hv,dv⟩ := hb
  refine ⟨i+j, coord R B^j * u + coord R B^i * v, ?_, ?_⟩
  · rw [mul_add, pow_add, map_add, map_mul, map_mul, map_pow, map_pow,
      ← hu, ← hv]
    ring
  · rw [map_add]
    refine (natDegree_add_le _ _).trans (max_le
      ((linear_coord_le φ _ _).trans ?_) ((linear_coord_le φ _ _).trans ?_)) <;> omega

theorem mul_inv (ha : Pole f φ n a) (y : W) (hy : f (coord R B) * y = 1) :
    Pole f φ n (a * y) := by
  obtain ⟨i,u,hu,du⟩ := ha
  refine ⟨i+1,u,?_,by omega⟩
  rw [pow_succ, mul_mul_mul_comm, hy, mul_one, hu]

theorem mul_const [IsScalarTower R R[X] B] (ha : Pole f φ n a) (r : R) :
    Pole f φ n (a * algebraMap R W r) := by
  obtain ⟨i,u,hu,du⟩ := ha
  refine ⟨i, Polynomial.C r • u, ?_, ?_⟩
  · have e : algebraMap R[X] B (Polynomial.C r) = algebraMap R B r :=
      (IsScalarTower.algebraMap_apply R R[X] B r).symm
    rw [← mul_assoc, hu, Algebra.smul_def, e, map_mul, f.commutes, mul_comm]
  · rw [map_smul,smul_eq_mul]
    exact (natDegree_C_mul_le _ _).trans du

end Pole

variable [Algebra R[X] C] [Algebra R C] [IsScalarTower R R[X] C]
    [IsScalarTower R R[X] B] (g : C →ₐ[R] W)
    (inv : f (coord R B) * g (coord R C) = 1)
    (hf : @IsLocalization.Away _ _ (coord R B) W _ f.toRingHom.toAlgebra)

include inv in
theorem pole_smul {n : ℕ} (a : R[X]) (c : C) (h : Pole f φ n (g c)) :
    Pole f φ n (g (a • c)) := by
  induction a using Polynomial.induction_on with
  | C r =>
    have e : algebraMap R[X] C (Polynomial.C r) = algebraMap R C r :=
      (IsScalarTower.algebraMap_apply R R[X] C r).symm
    rw [Algebra.smul_def,e,map_mul,g.commutes,mul_comm]
    exact h.mul_const _
  | add p q hp hq =>
    rw [add_smul,map_add]
    exact Pole.add hp hq
  | monomial i r hi =>
    rw [pow_succ,← mul_assoc,mul_comm _ X,mul_smul,Algebra.smul_def,map_mul,mul_comm]
    exact hi.mul_inv _ inv

include inv hf in
theorem uniform_pole [Module.Finite R[X] C] : ∃ n, ∀ c, Pole f φ n (g c) := by
  obtain ⟨m,s,hs⟩ := Module.Finite.exists_fin (R := R[X]) (M := C)
  choose N hN using fun j => pole_exists f φ hf (g (s j))
  obtain ⟨n,hn⟩ := Finite.exists_le N
  refine ⟨n, fun c => ?_⟩
  have hc : c ∈ Submodule.span R[X] (Set.range s) := hs.symm ▸ Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact (hN j).mono (hn j)
  | zero => rw [map_zero]; exact Pole.zero
  | add a b _ _ ha hb => rw [map_add]; exact Pole.add ha hb
  | smul a b _ hb => exact pole_smul f φ g inv a b hb

include hf in
omit [IsScalarTower R R[X] B] in
theorem pole_detect {n m : ℕ} (b : B) (h : Pole f φ n (f (coord R B)^m * f b))
    (hm : n < m) : φ b = 0 := by
  obtain ⟨l,c,e,hc⟩ := h
  letI := f.toRingHom.toAlgebra
  rw [← mul_assoc, ← pow_add, ← map_pow, ← map_mul] at e
  obtain ⟨a,ha⟩ := IsLocalization.Away.exists_of_eq (S := W) (coord R B) e
  rw [← mul_assoc,← pow_add] at ha
  have H := linear_coord_le φ c a
  rw [← ha,linear_coord] at H
  by_contra hb
  haveI : Nontrivial R := by
    by_contra! hR
    exact hb (Subsingleton.elim _ _)
  rw [natDegree_X_pow_mul _ hb] at H
  omega

include inv hf in
/-- Uniform vanishing of sections that are regular on the first chart
and have sufficiently high order at infinity. -/
theorem high_order_zero [Module.Finite R[X] B] [Module.Projective R[X] B]
    [Module.Finite R[X] C] :
    ∃ N : ℕ, ∀ (b : B) (c : C), f b = g (coord R C)^N * g c → b = 0 := by
  obtain ⟨m,a,ha⟩ := Module.Finite.exists_fin' R[X] B
  obtain ⟨u,hu⟩ := a.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  let q (j : Fin m) : B →ₗ[R[X]] R[X] := (LinearMap.proj j).comp u
  choose n hn using fun j => uniform_pole f (q j) g inv hf
  obtain ⟨t,ht⟩ := Finite.exists_le n
  refine ⟨t+1, ?_⟩
  intro b c e
  have he : f (coord R B)^(t+1) * f b = g c := by
    rw [e, ← mul_assoc, ← mul_pow, inv, one_pow, one_mul]
  have h : u b = 0 := by
    funext j
    apply pole_detect f (q j) hf (n := n j) (m := t+1) b
    · rw [he]; exact hn j c
    · exact Nat.lt_succ_of_le (ht j)
  have ex : a (u b) = b := DFunLike.congr_fun hu b
  rw [← ex,h,map_zero]

include inv hf in
/-- The lifted translation vector field acts locally nilpotently on the
étale algebra if the cover is finite étale across infinity. -/
theorem diff_nilpotent [Module.Finite R[X] B] [Module.Flat R[X] B]
    [Algebra.Etale R[X] B] [Module.Finite R[X] C] [Algebra.FormallyEtale R[X] C]
    (hg : @IsLocalization.Away _ _ (coord R C) W _ g.toRingHom.toAlgebra)
    (b : B) : ∃ n : ℕ, (diff R B)^[n] b = 0 := by
  haveI := Module.FinitePresentation.of_finite_of_finitePresentation R[X] B
  haveI : Module.Projective R[X] B := Module.Flat.projective_of_finitePresentation
  obtain ⟨N,hN⟩ := high_order_zero f g inv hf
  obtain ⟨n,c,hc⟩ := derivative_deep f g inv hf hg b N
  exact ⟨n,hN _ c hc⟩

end
end ConjectureE.EtaleLine
