import ConjectureEGeometry.WeilProper

/-! # Weil evaluation on all field factors of a local tensor algebra

For each F/k, the maximal ideals of F ⊗ K index the components. No choice
of a splitting field or algebraic closure occurs in the resulting bijection.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureEGeometry.ProjectiveWeil
open WeilAffine ZeroCycles
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K F : Type u} [Field k] [CharZero k] [Field K] [Field F] [Algebra k K] [Algebra k F] [Module.Finite k K]
    {T : Scheme.{u}} (p : T ⟶ Spec (.of K))

private abbrev factorSpec (j : Localization.Factor k F K) := Spec (.of (Localization.FactorField k F K j))

private def tensorFactors : K ⊗[k] F ≃+* (∀ j, Localization.FactorField k F K j) :=
  (Algebra.TensorProduct.comm k K F).toRingEquiv.trans (Localization.tensorEquiv k F K).toRingEquiv

/-- The j-th morphism Spec Eⱼ → Spec(K ⊗ F). -/
def factorInclusion (j : Localization.Factor k F K) : factorSpec j ⟶ Spec (.of (K ⊗[k] F)) :=
  Spec.map (CommRingCat.ofHom ((Pi.evalRingHom _ j).comp (tensorFactors (k := k) (K := K) (F := F)).toRingHom))

/-- The induced K-algebra structure on the individual factor. -/
abbrev factorStructure (j : Localization.Factor k F K) := factorInclusion j ≫ scalarMap (k := K) (K ⊗[k] F)

private def factorCofan : Cofan (fun j : Localization.Factor k F K => factorSpec j) :=
  Cofan.mk _ (fun j => factorInclusion j)

private def factorColimit : IsColimit (factorCofan (k := k) (K := K) (F := F)) := by
  apply Nonempty.some
  apply (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).mpr
  let ν := tensorFactors (k := k) (K := K) (F := F)
  let f := CommRingCat.ofHom ν.toRingHom
  haveI : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr ν.bijective
  have eq : Sigma.desc (f := fun j : Localization.Factor k F K => factorSpec j) (fun j => factorInclusion (k := k) (K := K) (F := F) j) =
      sigmaSpec (fun j : Localization.Factor k F K => CommRingCat.of (Localization.FactorField k F K j)) ≫ Spec.map f := by
    apply Sigma.hom_ext
    intro j
    rw [Sigma.ι_desc,ι_sigmaSpec_assoc,← Spec.map_comp]; rfl
  change IsIso (Sigma.desc (f := fun j : Localization.Factor k F K => factorSpec j) (fun j => factorInclusion (k := k) (K := K) (F := F) j))
  rw [eq]; infer_instance

def tensorFactorPoints : SchemePoints p (K ⊗[k] F) ≃ (∀ j : Localization.Factor k F K, OverHom (factorStructure j) p) where
  toFun x j := ⟨factorInclusion j ≫ x.val, by rw [Category.assoc,x.property]⟩
  invFun x := ⟨Cofan.IsColimit.desc factorColimit (fun j => (x j).val),by
    apply Cofan.IsColimit.hom_ext factorColimit
    intro j
    rw [Cofan.IsColimit.fac_assoc,(x j).property]; rfl⟩
  left_inv x := Subtype.ext (Cofan.IsColimit.hom_ext factorColimit _ _ fun j => Cofan.IsColimit.fac _ _ j)
  right_inv x := funext (fun j => Subtype.ext (Cofan.IsColimit.fac factorColimit (fun j => (x j).val) j))

variable {σ ι : Type u} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
    {i : T ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)} [IsClosedImmersion i] [Infinite K]

/-- The familiar local-points product, indexed here by the actual tensor factors. -/
def fieldFactorPoints : SchemePoints (structureMap b p (i := i)) F ≃
    ∀ j : Localization.Factor k F K, OverHom (factorStructure j) p :=
  (Equiv.ofBijective _ (fieldFamily_bijective b p)).trans (tensorFactorPoints p)

end
end ConjectureEGeometry.ProjectiveWeil
