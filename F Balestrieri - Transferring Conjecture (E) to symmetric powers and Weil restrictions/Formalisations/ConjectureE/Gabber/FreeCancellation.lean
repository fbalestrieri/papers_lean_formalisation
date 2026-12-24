import ConjectureE.Gabber.ProjectiveSummand
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-! # Cancellation of a free summand in sufficiently high rank -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι J : Type}

open scoped TensorProduct
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {d r m n : ℕ}

theorem free_at_unit_coordinate [Finite ι] (e : (M × R) ≃ₗ[R] (ι → R))
    (j : ι) (h : IsUnit (e (0,1) j)) : Free R M := by
  classical
  let J := {i : ι // i ≠ j}
  let l : (J → R) →ₗ[R] (ι → R) :=
    { toFun := fun x i => if hi : i ≠ j then x ⟨i,hi⟩ else 0
      map_add' := by intro x y; ext i; by_cases hi : i = j <;> simp [hi]
      map_smul' := by intro a x; ext i; by_cases hi : i = j <;> simp [hi] }
  have lj (x : J → R) : l x j = 0 := dif_neg (not_not.mpr rfl)
  let t := (LinearMap.fst R M R).comp (e.symm.toLinearMap.comp l)
  have he (r : R) : e (0,r) = r • e (0,1) := by
    rw [← map_smul]
    simp
  have ht : Function.Bijective t := by
    constructor
    · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro x hx
      let r := (e.symm (l x)).2
      have hy : e.symm (l x) = (0,r) := Prod.ext hx rfl
      have hz : l x = r • e (0,1) := (e.symm_apply_eq.mp hy).trans (he r)
      have hr : r = 0 := h.mul_left_eq_zero.mp ((congrFun hz j).symm.trans (lj x))
      rw [hr,zero_smul] at hz
      ext i
      exact (dif_pos i.property).symm.trans (congrFun hz i.val)
    · intro x
      obtain ⟨r,hr⟩ := (h.dvd : e (0,1) j ∣ e (x,0) j)
      let y := e (x,-r)
      have hj : y j = 0 := by
        unfold y
        rw [show (x,-r) = (x,0) - (0,r) by simp,map_sub,he,Pi.sub_apply,hr,Pi.smul_apply,
          smul_eq_mul,mul_comm,sub_self]
      have hy : l (fun i => y i.val) = y := by
        ext i
        by_cases hi : i ≠ j
        · exact dif_pos hi
        · obtain rfl := not_ne_iff.mp hi
          exact (lj _).trans hj.symm
      refine ⟨fun i => y i.val,?_⟩
      change (e.symm (l _)).1 = x
      rw [hy,show y = e (x,-r) from rfl,LinearEquiv.symm_apply_apply]
  exact Free.of_equiv (LinearEquiv.ofBijective t ht)

theorem move_vector (x : M × R) (l : Dual R M) (h : l x.1 = 1) :
    ∃ e : (M × R) ≃ₗ[R] (M × R), e (0,1) = x := by
  let a := LinearEquiv.skewProd (LinearEquiv.refl R R) (LinearEquiv.refl R M)
    (LinearMap.toSpanSingleton R M x.1)
  let b := LinearEquiv.skewProd (LinearEquiv.refl R M) (LinearEquiv.refl R R) ((x.2 - 1) • l)
  let c := LinearEquiv.prodComm R M R
  refine ⟨c.trans (a.trans (c.symm.trans b)),?_⟩
  simp [a,b,c,LinearEquiv.skewProd_apply,h,add_comm]

variable [Algebra k R] [Infinite k]

theorem Generated.cancel_one [Nontrivial R] (h : Generated k R d)
    [Module.Finite R M] [Projective R M] (hr : ∀ p : PrimeSpectrum R, d < rankAtStalk M p)
    [Free R (M × R)] : Free R M := by
  let b := finBasis R (M × R)
  let a := fun i => (b.coord i).comp (LinearMap.inl R M R)
  let v := fun i => (b i).1
  have he (z : M) : ∑ i, a i z • v i = z := by
    have H := congrArg (LinearMap.fst R M R) (b.sum_repr (z,0))
    rw [map_sum] at H
    exact H
  obtain ⟨c,l,hc⟩ := h.frame_summand hr v a he
  let t := fun i => algebraMap k R (c i)
  let x := b.equivFun.symm t
  have hx : l x.1 = 1 := by
    unfold x
    rw [Basis.equivFun_symm_apply,Prod.fst_sum]
    exact hc
  obtain ⟨u,hu⟩ := move_vector x l hx
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    simp [h] at hc
  apply free_at_unit_coordinate (u.trans b.equivFun) i
  rw [LinearEquiv.trans_apply,hu,show x = b.equivFun.symm t from rfl,LinearEquiv.apply_symm_apply]
  exact (isUnit_iff_ne_zero.mpr hi).map (algebraMap k R)

def split_last (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) :
    (M × (Fin (n+1) → R)) ≃ₗ[R] ((M × (Fin n → R)) × R) :=
  ((LinearEquiv.refl R M).prodCongr
    ((Fin.consLinearEquiv R (fun _ : Fin (n+1) => R)).symm.trans (.prodComm _ _ _))).trans
      (LinearEquiv.prodAssoc _ _ _ _).symm

theorem Generated.cancel [Nontrivial R] (h : Generated k R d)
    [Module.Finite R M] [Projective R M] (hr : ∀ p : PrimeSpectrum R, d < rankAtStalk M p)
    (n : ℕ) (H : Free R (M × (Fin n → R))) : Free R M := by
  induction n with
  | zero => exact Free.of_equiv (LinearEquiv.prodUnique (R := R) (M := M) (M₂ := Fin 0 → R))
  | succ n ih =>
    haveI := Free.of_equiv (split_last R M n)
    apply ih
    apply h.cancel_one
    intro p
    rw [rankAtStalk_prod,Pi.add_apply]
    exact lt_of_lt_of_le (hr p) (Nat.le_add_right _ _)

theorem Generated.free_of_stablyFree [Nontrivial R] (h : Generated k R d)
    [Module.Finite R M] [IsStablyFree R M] (hr : ∀ p : PrimeSpectrum R, d < rankAtStalk M p) :
    Free R M := by
  obtain ⟨N,_,_,_,_,_⟩ := IsStablyFree.exist_free_prod R M
  exact h.cancel hr (finrank R N) (Free.of_equiv
    ((LinearEquiv.refl R M).prodCongr (finBasis R N).equivFun))

end
end ConjectureE.Gabber
