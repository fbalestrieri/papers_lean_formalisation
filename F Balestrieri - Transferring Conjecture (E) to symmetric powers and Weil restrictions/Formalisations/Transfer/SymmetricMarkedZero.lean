import Transfer.SymmetricMarkedTuple

/-! # The zeroth symmetric power and the singleton case -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ProjectiveQuotient AffineSymmetricPower SymmetricPowerCharts
namespace ConjectureE.Transfer.Configuration.Marked
open Symmetric.Atlas
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 550000
set_option maxRecDepth 3100

variable {k : Type} [Field k] [CharZero k]

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type} {X : Scheme} (p : X ⟶ Spec (.of k))
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]

local notation "ε" => (∅ : Set (Equiv.Perm (Fin 0)))
local notation "G" => (Set.univ : Set (Equiv.Perm (Fin 0)))
local notation "s" => quotientStructure p (i := i) G

omit [CharZero k] in
theorem unordered_zero_iso : IsIso (unordered p (i := i) (Fin 0)) := by
  let t := forgetTransform p (i := i) (Set.subset_univ ε)
  haveI : ∀ U, IsIso (t.app U) := by
    intro U
    let A := sections p U
    let v := fixedInclusion (k := k) (A := A) (Set.subset_univ ε)
    have hv : Function.Bijective v := by
      refine ⟨fun x y h => Subtype.ext (show (v x).val = (v y).val from congrArg Subtype.val h),fun b => ⟨⟨b.val,?_⟩,rfl⟩⟩
      intro τ _
      rw [Subsingleton.elim τ 1,permute_one]
      rfl
    let e := (AlgEquiv.ofBijective v hv).toRingEquiv.toCommRingCatIso
    change IsIso (Spec.map e.hom)
    infer_instance
  haveI := NatIso.isIso_of_isIso_app t
  change IsIso (colimMap t)
  infer_instance

theorem zero_iso : IsIso s := by
  let D := ordered_product p (i := i) (ι := Fin 0)
  let t := quotientStructure p (i := i) ε
  let u := unordered p (i := i) (Fin 0)
  haveI : IsIso u := unordered_zero_iso p
  haveI : IsIso t := by
    let v := D.lift (𝟙 (Spec (.of k))) (fun l => Fin.elim0 l) (fun l => Fin.elim0 l)
    have hv : v ≫ t = 𝟙 _ := D.lift_over ..
    refine ⟨v,D.ext ?_ (fun l => Fin.elim0 l),hv⟩
    change (t ≫ v) ≫ t = 𝟙 _ ≫ t
    rw [Category.assoc,hv,Category.comp_id,Category.id_comp]
  have h : u ≫ s = t := forgetGlobal_over p (Set.subset_univ ε)
  have h' : s = inv u ≫ t := by rw [← h,IsIso.inv_hom_id_assoc]
  rw [h']
  infer_instance

/-- The convention Sym⁰ X = Spec k, witnessed by the structure map. -/
def zerothPower : globalQuotient p (i := i) G ≅ Spec (.of k) :=
  letI := zero_iso p (i := i)
  asIso s

/-- Evaluation identifies the singleton marked quotient with X. -/
theorem singleton_evaluation_iso (j : Fin 1) :
    IsIso (ProjectiveQuotient.evaluation p (i := i) j) := by
  haveI := zero_iso p (i := i)
  rw [← productIso_fst p j]
  infer_instance

end
end ConjectureE.Transfer.Configuration.Marked
