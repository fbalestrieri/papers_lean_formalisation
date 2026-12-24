import ConjectureE.Tsen.ProjectiveActions
import ConjectureE.Tsen.LinearDeterminants

/-! # Irreducible projective actions over C₁ fields -/

open Module
namespace ConjectureE.Tsen.Action
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {F L V : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup V] [Module L V]
    {c : Gal(L/F) → Gal(L/F) → Lˣ} (A : Action V c)

theorem basis_image {J : Type} [Fintype J] [Nonempty J] (b : Basis J L V) (g : Gal(L/F)) :
    ∃ B : Basis J L V, (∀ i, B i = A.act g (b i)) ∧
      ∀ v i, B.repr (A.act g v) i = g (b.repr v i) := by
  let w := fun i => A.act g (b i)
  have li : LinearIndependent L w := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    have he : ∑ j, g.symm (a j) • b j = 0 := by
      apply (A.act g).injective
      simp only [map_sum,A.scalar,AlgEquiv.apply_symm_apply,map_zero]
      exact ha
    exact g.symm.injective ((Fintype.linearIndependent_iff.mp b.linearIndependent _ he i).trans
      (map_zero _).symm)
  let B := basisOfLinearIndependentOfCardEqFinrank li (finrank_eq_card_basis b).symm
  have hw (i) : B i = A.act g (b i) := by
    rw [show ⇑B = w from coe_basisOfLinearIndependentOfCardEqFinrank ..]
  refine ⟨B,hw,fun v i => ?_⟩
  have hv : ∑ j, g (b.repr v j) • B j = A.act g v := by
    simp only [hw,← A.scalar,← map_sum,b.sum_repr]
  rw [← hv]
  exact congrFun (B.repr_sum_self _) i

theorem det_fixed [FiniteDimensional L V] [Nontrivial V] {T : Module.End L V}
    (ht : A.Fixed T) (g : Gal(L/F)) : g (LinearMap.det T) = LinearMap.det T := by
  classical
  let b := finBasis L V
  haveI := b.index_nonempty
  obtain ⟨B,hB,hr⟩ := A.basis_image b g
  have e : g.toRingEquiv.toRingHom.mapMatrix (LinearMap.toMatrix b b T) =
      LinearMap.toMatrix B B T := by
    ext i j
    change g (LinearMap.toMatrix b b T i j) = _
    rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,hB,ht g,hr]
  calc
    _ = g.toRingEquiv.toRingHom (LinearMap.toMatrix b b T).det := by
      rw [LinearMap.det_toMatrix]; rfl
    _ = _ := by rw [RingHom.map_det,e,LinearMap.det_toMatrix]

variable [FiniteDimensional F L] [IsGalois F L] [FiniteDimensional L V] [Nontrivial V]

omit [IsGalois F L] [Nontrivial V] in
theorem fixed_basis :
    ∃ (I : Type) (_ : Fintype I) (b : Basis I L (Module.End L V)), ∀ i, A.Fixed (b i) := by
  classical
  let b := Basis.ofSpan A.span_fixed.ge
  haveI := Module.Finite.finite_basis b
  exact ⟨_,Fintype.ofFinite _,b,fun i => Basis.ofSpan_subset A.span_fixed.ge (Set.mem_range_self i)⟩

omit [FiniteDimensional F L] [IsGalois F L] [FiniteDimensional L V] [Nontrivial V] in
theorem fixed_sum {I : Type} [Fintype I] (T : I → Module.End L V) (hT : ∀ i, A.Fixed (T i))
    (x : I → F) : A.Fixed (∑ i, algebraMap F L (x i) • T i) := by
  intro g v
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,A.scalar,
    AlgEquiv.commutes,fun i => hT i g v]

/-- In dimension at least two there is a nonzero singular endomorphism
commuting with the action. Its kernel is a proper invariant subspace. -/
theorem smaller (h : COne F) (hv : 1 < finrank L V) :
    ∃ W : Submodule L V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g v, v ∈ W → A.act g v ∈ W := by
  classical
  obtain ⟨I,_,b,hb⟩ := A.fixed_basis
  let B := finBasis L V
  haveI := B.index_nonempty
  let M := fun i => LinearMap.toMatrix B B (b i)
  let T (x : I → F) := ∑ i, algebraMap F L (x i) • b i
  have hd (x : I → F) :
      (∑ i, algebraMap F L (x i) • M i).det = LinearMap.det (T x) := by
    rw [← LinearMap.det_toMatrix B]
    simp only [T,M,map_sum,map_smul]
  have lt : Fintype.card (Fin (finrank L V)) < Fintype.card I := by
    rw [Fintype.card_fin,← finrank_eq_card_basis b,show finrank L (Module.End L V) = _ from finrank_linearMap L L V V]
    exact lt_mul_of_one_lt_right (by omega) hv
  obtain ⟨x,hx,he⟩ := singular_combination h M lt (by
    intro x
    rw [hd]
    exact (IsGalois.mem_range_algebraMap_iff_fixed _).mpr (A.det_fixed (A.fixed_sum _ hb x)))
  rw [hd] at he
  refine ⟨(T x).ker,LinearMap.det_eq_zero_iff_ker_ne_bot.mp he,?_,?_⟩
  · intro hk
    have hz : T x = 0 := LinearMap.ker_eq_top.mp hk
    have hz' := Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun i => algebraMap F L (x i)) hz
    exact hx (funext fun i => (algebraMap F L).injective ((hz' i).trans (map_zero _).symm))
  intro g v h'
  rw [LinearMap.mem_ker] at h' ⊢
  rw [show T x (A.act g v) = _ from A.fixed_sum _ hb x g v,h',map_zero]

end
end ConjectureE.Tsen.Action
