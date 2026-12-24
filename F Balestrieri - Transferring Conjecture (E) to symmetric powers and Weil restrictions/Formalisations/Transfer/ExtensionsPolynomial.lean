import Mathlib.Algebra.Polynomial.Eval.Irreducible
import ConjectureE.FinitePlaces.FiniteTensor
import Mathlib.RingTheory.Flat.TorsionFree

/-! # From one polynomial to a disjoint field with specified local algebras -/

open Polynomial
open scoped TensorProduct
namespace ConjectureE.Transfer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {F : Type} [Field F] {f : F[X]}

/-- The quotient algebra of a monic polynomial commutes with arbitrary
field extension, even if the resulting algebra is no longer a field. -/
def adjoinRoot_baseChange (hf : f.Monic) (E : Type) [Field E] [Algebra F E] :
    E ⊗[F] AdjoinRoot f ≃ₐ[E] AdjoinRoot (f.map (algebraMap F E)) := by
  let g := f.map (algebraMap F E)
  have hg : g.Monic := hf.map _
  let a : AdjoinRoot f →ₐ[F] AdjoinRoot g :=
    AdjoinRoot.mapAlgHom (Algebra.ofId F E) f g (dvd_refl _)
  let t : E ⊗[F] AdjoinRoot f →ₐ[E] AdjoinRoot g :=
    Algebra.TensorProduct.lift (Algebra.ofId E _) a (fun _ _ => Commute.all ..)
  have hr : t ((1 : E) ⊗ₜ[F] AdjoinRoot.root f) = AdjoinRoot.root g := by
    rw [show t = _ from rfl,Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    exact AdjoinRoot.map_root (algebraMap F E) f g (dvd_refl _)
  have ht : Function.Surjective t := by
    intro x
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
    refine ⟨aeval ((1 : E) ⊗ₜ[F] AdjoinRoot.root f) P,?_⟩
    rw [← aeval_algHom_apply,hr,AdjoinRoot.aeval_eq]
  haveI := hf.finite_adjoinRoot
  haveI := hg.finite_adjoinRoot
  have hdim : Module.finrank E (E ⊗[F] AdjoinRoot f) = Module.finrank E (AdjoinRoot g) := by
    rw [Module.finrank_baseChange,(AdjoinRoot.powerBasis' hf).finrank,
      (AdjoinRoot.powerBasis' hg).finrank,AdjoinRoot.powerBasis'_dim,AdjoinRoot.powerBasis'_dim]
    exact (natDegree_map (p := f) (algebraMap F E)).symm
  exact AlgEquiv.ofBijective t
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := t.toLinearMap)).mpr ht,ht⟩

/-- Globalisation after the simultaneous polynomial approximation step.
Irreducibility over the auxiliary extension gives both a field over the
base and linear disjointness. The same field realises the prescribed
quotient algebras at all the indicated completions. -/
theorem field_of_polynomial [NumberField F] (M : Type) [Field M] [Algebra F M]
    {I : Type} (E : I → Type) [∀ i, Field (E i)] [∀ i, Algebra F (E i)]
    (A : I → Type) [∀ i, CommRing (A i)] [∀ i, Algebra (E i) (A i)]
    (hf : f.Monic) (hirr : Irreducible (f.map (algebraMap F M)))
    (hA : ∀ i, Nonempty (AdjoinRoot (f.map (algebraMap F (E i))) ≃ₐ[E i] A i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L),
      Module.finrank F L = f.natDegree ∧ IsField (M ⊗[F] L) ∧
        ∀ i, Nonempty (E i ⊗[F] L ≃ₐ[E i] A i) := by
  haveI : Fact (Irreducible f) :=
    ⟨Monic.irreducible_of_irreducible_map (algebraMap F M) f hf hirr⟩
  haveI : Fact (Irreducible (f.map (algebraMap F M))) := ⟨hirr⟩
  haveI := hf.finite_adjoinRoot
  refine ⟨AdjoinRoot f,inferInstance,NumberField.of_module_finite F _,inferInstance,
    (AdjoinRoot.powerBasis' hf).finrank,?_,fun i => ?_⟩
  · exact (adjoinRoot_baseChange hf M).toMulEquiv.isField (Field.toIsField _)
  · obtain ⟨e⟩ := hA i
    exact ⟨(adjoinRoot_baseChange hf (E i)).trans e⟩

end
end ConjectureE.Transfer
