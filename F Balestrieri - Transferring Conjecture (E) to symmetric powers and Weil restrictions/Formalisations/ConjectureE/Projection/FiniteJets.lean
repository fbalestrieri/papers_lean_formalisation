import ConjectureE.Projection.ChangeParameters
import ConjectureEGeometry.PrincipalBaseChangeAffineDimension
import Mathlib.RingTheory.NoetherNormalization

/-! # Noether normalization with chosen first jets at a closed point -/

open Polynomial
namespace ConjectureE.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {s : Set A}

variable {ι : Type} {n : ℕ}

theorem integral_range {R : Type} [CommRing R] [Algebra k R]
    (g : R →ₐ[k] A) :
    g.toRingHom.IsIntegral ↔ ∀ a : A, IsIntegral g.range a := by
  constructor
  · intro h a
    obtain ⟨P,hP,h⟩ := h a
    refine ⟨P.map g.rangeRestrict.toRingHom,hP.map _,?_⟩
    rw [eval₂_map]
    exact h
  intro h
  have H := RingHom.isIntegral_of_surjective g.rangeRestrict.toRingHom g.rangeRestrict_surjective
  exact H.trans _ g.range.val.toRingHom h

theorem finite_parameters [Algebra.FiniteType k A] (x : ι → A) :
    (MvPolynomial.aeval (R := k) x).toRingHom.Finite ↔
      ∀ a : A, IsIntegral (Algebra.adjoin k (Set.range x)) a := by
  rw [← MvPolynomial.aeval_range,← integral_range,
    RingHom.finite_iff_isIntegral_and_finiteType]
  refine and_iff_left ?_
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k (MvPolynomial ι k))
  rw [show (MvPolynomial.aeval x).toRingHom.comp (algebraMap k (MvPolynomial ι k)) =
    algebraMap k A from RingHom.ext fun c => (MvPolynomial.aeval x).commutes c]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem parameters [Nontrivial A] [Algebra.FiniteType k A] (hd : ringKrullDim A ≤ n) :
    ∃ x : Fin n → A, ∀ a : A, IsIntegral (Algebra.adjoin k (Set.range x)) a := by
  classical
  obtain ⟨s,g,hg,fg⟩ := exists_finite_inj_algHom_of_fg k A
  have H := ConjectureEGeometry.PrincipalBaseChange.ringKrullDim_of_integral_injective
    g.toRingHom hg (RingHom.finite_iff_isIntegral_and_finiteType.mp fg).1
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_fin] at H
  rw [H] at hd
  have le : s ≤ n := by exact_mod_cast hd
  let v : Fin s → A := g ∘ MvPolynomial.X
  have h : ∀ a : A, IsIntegral (Algebra.adjoin k (Set.range v)) a := by
    apply (finite_parameters _).mp
    unfold v
    rw [← MvPolynomial.aeval_unique]
    exact fg
  let x := Function.extend (Fin.castLE le) v (fun _ => 0)
  refine ⟨x,integral_replace h ?_⟩
  rintro _ ⟨i,rfl⟩
  exact integral_in ⟨Fin.castLE le i,Function.Injective.extend_apply (Fin.castLE_injective le) ..⟩

theorem centred [Nontrivial A] [Algebra.FiniteType k A] (hd : ringKrullDim A ≤ n)
    {F : Type} [Field F] [Algebra k F] [Module.Finite k F] (e : A →ₐ[k] F) :
    ∃ x : Fin n → A, (∀ i, e (x i) = 0) ∧
      ∀ a : A, IsIntegral (Algebra.adjoin k (Set.range x)) a := by
  obtain ⟨u,h⟩ := parameters (k := k) hd
  let P (i : Fin n) := minpoly k (e (u i))
  let x (i : Fin n) := aeval (u i) (P i)
  refine ⟨x,fun i => ?_,integral_replace h ?_⟩
  · unfold x
    rw [← aeval_algHom_apply]
    exact minpoly.aeval _ _
  rintro _ ⟨i,rfl⟩
  let B := Algebra.adjoin k (Set.range x)
  have hi := IsIntegral.of_finite k (e (u i))
  have hm : (P i).Monic := minpoly.monic hi
  refine IsIntegral.of_aeval_monic (hm.map (algebraMap k B)) ?_ ?_
  · rw [hm.natDegree_map]
    exact (minpoly.natDegree_pos hi).ne'
  rw [aeval_def,eval₂_map,← IsScalarTower.algebraMap_eq]
  exact integral_in (k := k) (s := Set.range x) (Set.mem_range_self i)

/-- Replace any choice of functions by a finite projection on a closed
subscheme, while preserving all values and differentials at the point. -/
theorem finite_jets {D F : Type} [CommRing D]
    [Nontrivial D] [Algebra k D] [Algebra.FiniteType k D] [Field F] [Algebra k F]
    [Module.Finite k F] (q : A →ₐ[k] D) (hq : Function.Surjective q)
    (e : D →ₐ[k] F) (hd : ringKrullDim D ≤ n) (v : Fin n → A) :
    ∃ f : Fin n → A, (∀ i, f i - v i ∈ RingHom.ker (e.comp q) ^ 2) ∧
      (MvPolynomial.aeval (R := k) (q ∘ f)).toRingHom.Finite := by
  obtain ⟨x,hx,h⟩ := centred hd e
  have H : ∀ a : D, IsIntegral (Algebra.adjoin k
      ((∅ : Set D) ∪ x '' (Finset.univ : Finset (Fin n)))) a := by
    rw [Set.empty_union,Finset.coe_univ,Set.image_univ]
    exact h
  obtain ⟨N,hN,he⟩ := change_many x (q ∘ v) Finset.univ H
  choose r hr using fun i => hq (x i)
  let f (i : Fin n) := v i - r i ^ N i
  refine ⟨f,fun i => ?_,(finite_parameters _).mpr ?_⟩
  · have hm : r i ∈ RingHom.ker (e.comp q) := by
      rw [RingHom.mem_ker,AlgHom.comp_apply,hr,hx]
    have hn := Ideal.pow_mem_pow hm (N i)
    unfold f
    rw [sub_right_comm,sub_self,zero_sub]
    exact (RingHom.ker (e.comp q) ^ 2 : Ideal A).neg_mem ((Ideal.pow_le_pow_right (hN i)) hn)
  have hc : q ∘ f = fun i => (q ∘ v) i - x i ^ N i := by
    funext i
    simp only [Function.comp_apply,f,map_sub,map_pow,hr]
  rw [hc]
  rw [Set.empty_union,Finset.coe_univ,Set.image_univ] at he
  exact he

end
end ConjectureE.Projection
