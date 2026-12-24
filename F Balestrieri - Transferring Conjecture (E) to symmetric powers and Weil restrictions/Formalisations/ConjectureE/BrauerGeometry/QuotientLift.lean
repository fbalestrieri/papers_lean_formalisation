import Mathlib.RingTheory.RingHom.Smooth

/-! # Descent of square-zero lifts through monic polynomials -/

namespace ConjectureE.BrauerGeometry.Quotient
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3500

open Polynomial
variable {k R A B C T : Type} [Field k] [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [CommRing T]

theorem retraction [Nontrivial T] {P : T[X]} (hp : P.Monic) (hd : 0 < P.natDegree) :
    ∃ l : AdjoinRoot P →ₗ[T] T, l 1 = 1 := by
  refine ⟨(Polynomial.lcoeff T 0).comp (AdjoinRoot.modByMonicHom hp),?_⟩
  rw [LinearMap.comp_apply,← (map_one (AdjoinRoot.mk P)),AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hp).mpr (by rw [degree_one]; exact natDegree_pos_iff_degree_pos.mp hd)]
  exact coeff_one_zero

section Split
variable [Algebra T C] (l : C →ₗ[T] T) (hl : l 1 = 1) (I : Ideal T)
local notation "f" => algebraMap T C
local notation "J" => I.map (algebraMap T C)

include hl in
theorem retract_scalar (t : T) : l (f t) = t := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,hl,smul_eq_mul,mul_one]

theorem retract_in (x : C) (hx : x ∈ J) : l x ∈ I := by
  change x ∈ (J).restrictScalars T at hx
  rw [← Ideal.smul_top_eq_map] at hx
  refine Submodule.smul_induction_on (p := fun y => l y ∈ I) hx ?_ ?_
  · intro a ha b _
    rw [map_smul,smul_eq_mul]
    exact Ideal.mul_mem_right _ _ ha
  · intro a b ha hb
    rw [map_add]
    exact Ideal.add_mem _ ha hb

include hl in
theorem retract_mul (hI : I ^ 2 = ⊥) {x y : C} {a b : T}
    (hx : x - f a ∈ J) (hy : y - f b ∈ J) : l (x * y) = l x * l y := by
  have he := Ideal.mul_mem_mul hx hy
  rw [← pow_two,← Ideal.map_pow,hI,Ideal.map_bot,Ideal.mem_bot] at he
  have hu := Ideal.mul_mem_mul (retract_in l I _ hx) (retract_in l I _ hy)
  rw [← pow_two,hI,Ideal.mem_bot,map_sub,map_sub,retract_scalar l hl,retract_scalar l hl] at hu
  have hv := congrArg l he
  rw [sub_mul,mul_sub,mul_sub,mul_comm x (f b),← Algebra.smul_def,
    ← Algebra.smul_def,← map_mul,map_sub,map_sub,map_sub,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,retract_scalar l hl,map_zero] at hv
  linear_combination hv - hu

variable [Algebra k T] [Algebra k C] [Algebra k R] [IsScalarTower k T C]

include hl in
theorem descend_linear (hI : I ^ 2 = ⊥) (u : R →ₐ[k] C) (a : R →ₐ[k] T ⧸ I)
    (hu : ∀ r, ∃ t, Ideal.Quotient.mk I t = a r ∧ u r - f t ∈ J) :
    ∃ v : R →ₐ[k] T, (Ideal.Quotient.mkₐ k I).comp v = a := by
  choose t ht he using hu
  let v : R →ₐ[k] T := {
    toFun r := l (u r)
    map_one' := by rw [map_one,hl]
    map_zero' := by rw [map_zero,map_zero]
    map_add' x y := by rw [map_add,map_add]
    map_mul' x y := by rw [map_mul,retract_mul l hl I hI (he x) (he y)]
    commutes' c := by rw [u.commutes,IsScalarTower.algebraMap_apply k T C,retract_scalar l hl] }
  refine ⟨v,AlgHom.ext fun x => ?_⟩
  change Ideal.Quotient.mk I (l (u x)) = _
  rw [← ht,← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
  have h := retract_in l I _ (he x)
  rwa [map_sub,retract_scalar l hl] at h

end Split

end
end ConjectureE.BrauerGeometry.Quotient
