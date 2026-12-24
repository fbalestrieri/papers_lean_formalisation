import Mathlib.RingTheory.Flat.TorsionFree

/-! # Trivializing a multiplicative descent datum -/

open scoped TensorProduct
open Algebra.TensorProduct
namespace ConjectureE.LineDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 450000
set_option maxRecDepth 3500

variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

abbrev left : B →ₐ[A] B ⊗[A] B := includeLeft
abbrev right : B →ₐ[A] B ⊗[A] B := includeRight

abbrev p12 : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B) :=
  Algebra.TensorProduct.map (AlgHom.id A B) (left A B)

abbrev p13 : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B) :=
  Algebra.TensorProduct.map (AlgHom.id A B) (right A B)

abbrev p23 : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B) := includeRight

variable {A B} (d : B ⊗[A] B)

def Equation : Prop := p13 A B d = p12 A B d * p23 A B d

def diff : B →ₗ[A] B ⊗[A] B :=
  (right A B).toLinearMap - (LinearMap.mulRight A d).comp (left A B).toLinearMap

theorem diff_apply (b : B) : diff d b = 1 ⊗ₜ[A] b - (b ⊗ₜ[A] 1) * d := rfl

theorem on_tensor (x : B ⊗[A] B) :
    (diff d).lTensor B x = p13 A B x - p12 A B x * p23 A B d := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,zero_mul,sub_zero]
  | add x y hx hy =>
    rw [map_add,map_add,map_add,add_mul,hx,hy,sub_add_sub_comm]
  | tmul x y =>
    rw [LinearMap.lTensor_tmul,diff_apply,TensorProduct.tmul_sub,p12,p13,p23,
      map_tmul,map_tmul,includeRight_apply,includeLeft_apply,includeRight_apply,
      tmul_mul_tmul,mul_one,AlgHom.id_apply]

/-- The cocycle itself belongs to the kernel after tensoring. Hence there
is a nonzero solution over the covering ring. -/
theorem solution [Module.Flat A B] (h : Equation d) (hd : d ≠ 0) :
    ∃ b : B, b ≠ 0 ∧ 1 ⊗ₜ[A] b = (b ⊗ₜ[A] 1) * d := by
  have he := Module.Flat.lTensor_exact B (LinearMap.exact_subtype_ker_map (diff d))
  obtain ⟨x,hx⟩ := (he d).mp (by rw [on_tensor]; exact sub_eq_zero.mpr h)
  by_contra! h0
  apply hd
  rw [← hx]
  clear hx
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add,hx,hy,zero_add]
  | tmul x y =>
    have hy := LinearMap.mem_ker.mp y.property
    rw [diff_apply,sub_eq_zero] at hy
    have e : y.val = 0 := by_contra fun ne => h0 y.val ne hy
    rw [LinearMap.lTensor_tmul,Submodule.subtype_apply,e,TensorProduct.tmul_zero]

/-- If a solution generates an ideal on the cover, that ideal is extended
from the base. This uses flatness once more, with the quotient by the
solution in place of the first factor. -/
theorem solution_ideal [Module.Flat A B] {b : B} (hb : 1 ⊗ₜ[A] b = (b ⊗ₜ[A] 1) * d) :
    b ∈ Ideal.map (algebraMap A B)
      (Ideal.comap (algebraMap A B) (Ideal.span {b})) := by
  let I := Ideal.span {b}
  let q := Ideal.Quotient.mkₐ A I
  let f := Algebra.linearMap A (B ⧸ I)
  have he : Algebra.TensorProduct.map q (AlgHom.id A B) (1 ⊗ₜ[A] b) = 0 := by
    have eq : q b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [hb,map_mul,map_tmul,eq,TensorProduct.zero_tmul,zero_mul]
  have hk : f.rTensor B (1 ⊗ₜ[A] b) = 0 := by
    rw [LinearMap.rTensor_tmul]
    rw [map_tmul,map_one,AlgHom.id_apply] at he
    change (algebraMap A (B ⧸ I) 1) ⊗ₜ[A] b = _
    rwa [map_one]
  obtain ⟨x,hx⟩ := (Module.Flat.rTensor_exact B (LinearMap.exact_subtype_ker_map f) _).mp hk
  have hm : TensorProduct.lid A B ((LinearMap.ker f).subtype.rTensor B x) = b := by
    rw [hx,TensorProduct.lid_tmul,one_smul]
  conv_rhs => rw [← hm]
  clear hx hm
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]; exact Ideal.zero_mem _
  | add x y hx hy => rw [map_add,map_add]; exact Ideal.add_mem _ hx hy
  | tmul x y =>
    rw [LinearMap.rTensor_tmul,Submodule.subtype_apply,TensorProduct.lid_tmul,Algebra.smul_def]
    apply Ideal.mul_mem_right
    apply Ideal.mem_map_of_mem
    change algebraMap A B x.val ∈ I
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact LinearMap.mem_ker.mp x.property

variable [Module.Flat A B]

theorem generic_solution (h : Equation d) (hd : d ≠ 0) :
    ∃ (b : B) (a : A), a ≠ 0 ∧ b ∣ algebraMap A B a ∧
      right A B b = left A B b * d := by
  obtain ⟨b,hb,e⟩ := solution d h hd
  let I := Ideal.comap (algebraMap A B) (Ideal.span {b})
  have hm := solution_ideal d e
  have hn : I ≠ ⊥ := by
    intro hi
    change b ∈ Ideal.map (algebraMap A B) I at hm
    rw [hi,Ideal.map_bot,Ideal.mem_bot] at hm
    exact hb hm
  obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨b,a,ne,Ideal.mem_span_singleton.mp ha,e⟩

/-- On a principal ideal domain all such data split by a unit. -/
theorem pid_solution [IsDomain A] [IsPrincipalIdealRing A] (h : Equation d) (hd : d ≠ 0) :
    ∃ u : Bˣ, right A B (u : B) = left A B (u : B) * d := by
  obtain ⟨b,hb,e⟩ := solution d h hd
  have hm := solution_ideal d e
  let I := Ideal.comap (algebraMap A B) (Ideal.span {b})
  obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal I
  change I = Ideal.span {a} at ha
  have hdiv : b ∣ algebraMap A B a := by
    apply Ideal.mem_span_singleton.mp
    change a ∈ I
    rw [ha]
    exact Ideal.subset_span (by simp)
  change b ∈ Ideal.map (algebraMap A B) I at hm
  rw [ha,Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton] at hm
  obtain ⟨m,hm⟩ := hm
  have hn : a ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_mul] at hm
    exact hb hm
  obtain ⟨t,ht⟩ := hdiv
  have hu : IsUnit m := by
    apply IsUnit.of_mul_eq_one t
    apply smul_right_injective B hn
    dsimp only
    rw [Algebra.smul_def,Algebra.smul_def,← mul_assoc,← hm,mul_one,← ht]
  refine ⟨hu.unit,?_⟩
  apply smul_right_injective (B ⊗[A] B) hn
  dsimp only
  rw [← smul_mul_assoc,← map_smul,← map_smul,IsUnit.unit_spec,Algebra.smul_def,← hm]
  exact e

end
end ConjectureE.LineDescent
