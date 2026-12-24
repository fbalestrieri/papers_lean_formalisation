import Transfer.WeilExtension

/-!
# Multiplicities of the Weil transfer over every algebraically closed field

The construction used an algebraic closure of the ground field. We prove that
the product formula is independent of that choice and valid on all points
over any algebraically closed overfield, including after transcendental
extension. This is the scalar extension step in Lemma 4.1(iv).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ProjectiveWeil
open ConjectureE.Weil
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K L Ω : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
  [Module.Finite k K] [Field L] [Algebra k L] [IsAlgClosed L]
  [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra L Ω] [IsScalarTower k L Ω]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsProper p]
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

local notation "W" => structureMap b p (i := j)

def embeddings : (K →ₐ[k] L) ≃ (K →ₐ[k] Ω) :=
  Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits Ω L (fun _ => IsAlgClosed.splits _)

omit [IsProper p] in
theorem tuple_extend (x : Points W L) (a : K →ₐ[k] L) :
    (tuple b p j (extend (Ω := Ω) L W x) (embeddings a)).val =
      ZeroCycle.toBase L Ω ≫ (tuple b p j x a).val := by
  rw [tuple_apply,tuple_apply,← Category.assoc]
  apply congrArg (· ≫ evaluation b p (i := j))
  unfold insert
  apply pullback.hom_ext
  · rw [pullback.lift_fst,Category.assoc,pullback.lift_fst]; rfl
  · rw [pullback.lift_snd,Category.assoc,pullback.lift_snd]
    unfold fieldMap ZeroCycle.toBase
    rw [← Spec.map_comp]
    rfl

omit [CharZero K] [IsAlgClosed Ω] in
theorem factor_lift (a : K →ₐ[k] L) (x : OverHom (fieldMap (embeddings (Ω := Ω) a)) p)
    (hx : IsClosed {x.val (IsLocalRing.closedPoint Ω)}) :
    ∃ y : OverHom (fieldMap a) p, ZeroCycle.toBase L Ω ≫ y.val = x.val := by
  letI : Algebra K L := a.toRingHom.toAlgebra
  letI : Algebra K Ω := (embeddings (Ω := Ω) a).toRingHom.toAlgebra
  haveI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨y,hy⟩ := lift_closed L p x hx
  exact ⟨y,congrArg Subtype.val hy⟩

theorem tuple_lift (x : Points W Ω)
    (hx : ∀ a, IsClosed {(tuple b p j x a).val (IsLocalRing.closedPoint Ω)}) :
    ∃ y : Points W L, extend L W y = x := by
  choose v hv using fun a : K →ₐ[k] L => factor_lift p a _ (hx (embeddings a))
  refine ⟨(tuple b p j).symm v,(tuple b p j).injective ?_⟩
  funext a
  obtain ⟨i,rfl⟩ := (embeddings (L := L)).surjective a
  apply Subtype.ext
  rw [tuple_extend,Equiv.apply_symm_apply,hv]

theorem value_transfer_alg (z : ZeroCycle X) (x : Points W (AlgebraicClosure k)) :
    value (transfer b p j z) x.val =
      ∏ a, value z (tuple b p j x a).val := by
  let D := projective (Ω := AlgebraicClosure k) b p j
  rw [value_closed W _ x]
  refine (D.coeff_cycle z x).trans (Finset.prod_congr rfl fun a _ => ?_)
  exact (multiplicity_closed z ((D.source a).proj (D.split x a))).symm

theorem value_transfer_extend [Algebra (AlgebraicClosure k) Ω]
    [IsScalarTower k (AlgebraicClosure k) Ω] (z : ZeroCycle X)
    (x : Points W (AlgebraicClosure k)) :
    value (transfer b p j z) (extend (Ω := Ω) (AlgebraicClosure k) W x).val =
      ∏ a, value z (tuple b p j (extend (Ω := Ω) (AlgebraicClosure k) W x) a).val := by
  change value (transfer b p j z) (ZeroCycle.toBase _ _ ≫ x.val) = _
  rw [value_comp,value_transfer_alg]
  refine Fintype.prod_equiv embeddings _ _ fun a => ?_
  rw [tuple_extend,value_comp]

/-- Over any algebraically closed extension, the transfer has the product
of the conjugate multiplicities. This includes points of multiplicity zero. -/
theorem value_transfer (z : ZeroCycle X) (x : Points W Ω) :
    value (transfer b p j z) x.val = ∏ a, value z (tuple b p j x a).val := by
  let i : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure k) Ω := i.toRingHom.toAlgebra
  haveI : IsScalarTower k (AlgebraicClosure k) Ω := IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  by_cases h : ∃ y : Points W (AlgebraicClosure k), extend (AlgebraicClosure k) W y = x
  · obtain ⟨y,rfl⟩ := h
    exact value_transfer_extend b p j z y
  have hx : ¬ IsClosed {x.val (IsLocalRing.closedPoint Ω)} :=
    fun e => h (lift_closed (AlgebraicClosure k) W x e)
  have hn : ¬ ∀ a, IsClosed {(tuple b p j x a).val (IsLocalRing.closedPoint Ω)} :=
    fun e => h (tuple_lift b p j x e)
  obtain ⟨a,ha⟩ := not_forall.mp hn
  have H (Y : Scheme.{0}) (v : ZeroCycle Y) (u : Spec (.of Ω) ⟶ Y)
      (hu : ¬IsClosed {u (IsLocalRing.closedPoint Ω)}) : value v u = 0 := by
    classical
    rw [value,multiplicity,dif_neg hu]
  rw [H _ _ _ hx]
  exact (Finset.prod_eq_zero (Finset.mem_univ a) (H _ _ _ ha)).symm

end ConjectureE.Transfer.Weil
