import Transfer.SymmetricMarkedAlgebra

/-! # The symmetric power of the remaining entries

The tensor product with the marked copy of A preserves the invariant
subalgebra of the permutation action. We use the sum over the finite group
and the invertibility of its order in characteristic zero. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ProjectiveQuotient AffineSymmetricPower SymmetricPowerCharts
open scoped TensorProduct
namespace ConjectureE.Transfer.Configuration.Marked
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 2200

variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {n : ℕ} (j : Fin (n+1))
local notation "P" => ProductAlgebra k A (Fin n)
local notation "Q" => ProductAlgebra k A (Fin (n+1))
local notation "G" => Equiv.Perm (Fin n)
local notation "H" => stabilizer j
local notation "D" => fixedChart k A (Set.univ : Set G)
local notation "M" => fixedChart k A H

open Algebra.TensorProduct

def tensorEmbedding : A ⊗[k] D →ₐ[k] A ⊗[k] P :=
  Algebra.TensorProduct.map (AlgHom.id k A) (D).val

theorem tensorEmbedding_injective :
    Function.Injective (tensorEmbedding (k := k) (A := A) (n := n)) :=
  TensorProduct.map_injective_of_flat_flat (LinearMap.id : A →ₗ[k] A) (D).val.toLinearMap
    Function.injective_id Subtype.val_injective

def action (σ : G) : A ⊗[k] P →ₐ[k] A ⊗[k] P :=
  Algebra.TensorProduct.map (AlgHom.id k A) (permute σ)

theorem sum_fixed (b : P) : (∑ σ : G, permute σ b) ∈ D := by
  intro τ _
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  exact (DFunLike.congr_fun (permute_mul k A (Fin n) τ σ) b).symm

theorem sum_image (x : A ⊗[k] P) :
    ∃ y : A ⊗[k] D, tensorEmbedding (k := k) (A := A) (n := n) y =
      ∑ σ : G, action (k := k) (A := A) σ x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,ha,hb]; simp only [map_add,Finset.sum_add_distrib]⟩
  | tmul a b =>
    refine ⟨a ⊗ₜ[k] (⟨_,sum_fixed b⟩ : D),?_⟩
    change a ⊗ₜ[k] (∑ σ : G, permute σ b) = ∑ σ : G, a ⊗ₜ[k] permute σ b
    rw [TensorProduct.tmul_sum]

theorem fixed_image [CharZero k] (x : A ⊗[k] P)
    (hx : ∀ σ : G, action (k := k) (A := A) σ x = x) :
    ∃ y : A ⊗[k] D, tensorEmbedding (k := k) (A := A) (n := n) y = x := by
  obtain ⟨y,hy⟩ := sum_image x
  have hc : (Fintype.card G : k) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨(Fintype.card G : k)⁻¹ • y,?_⟩
  rw [map_smul,hy]
  simp only [hx,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀ hc]

theorem assemble_action (σ : G) (x : A ⊗[k] P) :
    assemble (A := A) (k := k) j (action (k := k) (A := A) σ x) =
      permute (σ.extendDomain (finSuccAboveEquiv j)) (assemble (A := A) (k := k) j x) := by
  let τ := σ.extendDomain (finSuccAboveEquiv j)
  have ht : τ j = j := σ.extendDomain_apply_not_subtype _ (not_not.mpr rfl)
  have hs (l) : τ (j.succAbove l) = j.succAbove (σ l) :=
    σ.extendDomain_apply_image (finSuccAboveEquiv j) l
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul a b =>
    change assemble (A := A) (k := k) j (a ⊗ₜ[k] permute σ b) =
      permute τ (assemble (A := A) (k := k) j (a ⊗ₜ[k] b))
    rw [assemble,lift_tmul,lift_tmul,map_mul,permute_coord,ht,
      omitTensor_permute j τ σ hs]

/-- Pullback from the marked factor times the symmetric power of the
other factors to the quotient by the point stabilizer. -/
def assembleMarked : A ⊗[k] D →ₐ[k] M :=
  lift (markedCoordinate k A _ j) (omitFixed j) fun _ _ => Commute.all _ _

theorem assembleMarked_val (y : A ⊗[k] D) :
    (assembleMarked (k := k) (A := A) j y).val =
      assemble (k := k) (A := A) j (tensorEmbedding (k := k) (A := A) (n := n) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,Subalgebra.coe_add,hx,hy]
  | tmul a b =>
    rw [assembleMarked,lift_tmul,tensorEmbedding,map_tmul,assemble,lift_tmul]
    rfl

theorem assembleMarked_bijective [CharZero k] :
    Function.Bijective (assembleMarked (k := k) (A := A) j) := by
  obtain ⟨hi,hs⟩ := assemble_bijective (A := A) (k := k) j
  constructor
  · intro y z h
    apply tensorEmbedding_injective
    apply hi
    rw [← assembleMarked_val,← assembleMarked_val,h]
  intro b
  obtain ⟨x,hx⟩ := hs b.val
  have ha (σ : G) : action (k := k) (A := A) σ x = x := by
    apply hi
    rw [assemble_action,hx]
    exact b.property _ (σ.extendDomain_apply_not_subtype (finSuccAboveEquiv j) (not_not.mpr rfl))
  obtain ⟨y,hy⟩ := fixed_image x ha
  exact ⟨y,Subtype.ext (by rw [assembleMarked_val,hy,hx])⟩

def factorEquiv [CharZero k] : A ⊗[k] D ≃ₐ[k] M :=
  AlgEquiv.ofBijective _ (assembleMarked_bijective j)

end
end ConjectureE.Transfer.Configuration.Marked
