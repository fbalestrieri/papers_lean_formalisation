import ConjectureEGeometry.GlobalIncidence

/-! # The affine chart of the stabilizer quotient

Splitting off a marked tensor factor identifies invariants under the
point stabilizer with the tensor product of its coordinate algebra and
the invariant algebra of the remaining factors. -/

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

/-- Pull back a function in the unmarked coordinates along deletion of
the j-th entry. -/
def omitTensor : P →ₐ[k] Q :=
  evaluate fun l => coord k A _ (j.succAbove l)

@[simp] theorem omitTensor_coord (l : Fin n) (a : A) :
    omitTensor j (coord k A _ l a) = coord k A _ (j.succAbove l) a :=
  evaluate_single _ _ _

theorem omitTensor_map (f : A →ₐ[k] B) :
    (tensorMap f).comp (omitTensor j) = (omitTensor j).comp (tensorMap f) := by
  apply PiTensorProduct.algHom_ext
  intro l
  apply AlgHom.ext
  intro a
  change tensorMap f (omitTensor j (coord k A _ l a)) =
    omitTensor j (tensorMap f (coord k A _ l a))
  rw [omitTensor_coord,tensorMap_coord,tensorMap_coord,omitTensor_coord]

theorem omitTensor_permute (τ : Equiv.Perm (Fin (n+1))) (σ : G)
    (h : ∀ l, τ (j.succAbove l) = j.succAbove (σ l)) (b : P) :
    permute τ (omitTensor j b) = omitTensor j (permute σ b) := by
  suffices (permute τ).comp (omitTensor (A := A) (k := k) j) =
      (omitTensor j).comp (permute σ) from DFunLike.congr_fun this b
  apply PiTensorProduct.algHom_ext
  intro l
  apply AlgHom.ext
  intro a
  change permute τ (omitTensor j (coord k A _ l a)) =
    omitTensor j (permute σ (coord k A _ l a))
  rw [omitTensor_coord,permute_coord,permute_coord,omitTensor_coord,h]

theorem permute_rest (τ : Equiv.Perm (Fin (n+1))) (ht : τ ∈ H) :
    ∃ σ : G, ∀ l, τ (j.succAbove l) = j.succAbove (σ l) := by
  have ht' : τ j = j := ht
  have h (x) : τ x ≠ j ↔ x ≠ j := by rw [← ht',ne_eq,τ.injective.eq_iff,ht']
  let r := τ.subtypePerm (p := fun x => x ≠ j) h
  let e := finSuccAboveEquiv j
  refine ⟨e.symm.permCongr r,fun l => ?_⟩
  change (r (e l)).val = (e ((e.symm.permCongr r) l)).val
  rw [Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply]

/-- Pullback of a symmetric function on the remaining n entries. -/
def omitFixed : D →ₐ[k] M :=
  ((omitTensor j).comp (D).val).codRestrict _ (by
    intro b τ ht
    obtain ⟨σ,hσ⟩ := permute_rest j τ ht
    exact (omitTensor_permute j τ σ hσ b.val).trans
      (congrArg (omitTensor j) (b.property σ (Set.mem_univ _))))

theorem omitFixed_map (f : A →ₐ[k] B) :
    (fixedMap H f).comp (omitFixed j) =
      (omitFixed j).comp (fixedMap (Set.univ : Set G) f) :=
  AlgHom.ext fun b => Subtype.ext (DFunLike.congr_fun (omitTensor_map j f) b.val)

open Algebra.TensorProduct

def assemble : A ⊗[k] P →ₐ[k] Q :=
  lift (coord k A _ j) (omitTensor j) fun _ _ => Commute.all _ _

theorem assemble_left (a : A) :
    assemble (A := A) (k := k) j (includeLeft (S := k) a) = coord k A _ j a := by
  rw [assemble,includeLeft_apply,lift_tmul,map_one,mul_one]

theorem assemble_right (b : P) :
    assemble (A := A) (k := k) j (includeRight b) = omitTensor j b := by
  rw [assemble,includeRight_apply,lift_tmul,map_one,one_mul]

def disassemble : Q →ₐ[k] A ⊗[k] P :=
  evaluate (Fin.insertNth (α := fun _ => A →ₐ[k] A ⊗[k] P) j includeLeft
    fun l => includeRight.comp (coord k A _ l))

theorem disassemble_left (a : A) :
    disassemble (A := A) (k := k) j (coord k A _ j a) = includeLeft (S := k) a := by
  unfold disassemble coord
  rw [evaluate_single,Fin.insertNth_apply_same]

theorem disassemble_right (b : P) :
    disassemble (A := A) (k := k) j (omitTensor j b) = includeRight b := by
  suffices (disassemble (k := k) (A := A) j).comp (omitTensor j) = includeRight from
    DFunLike.congr_fun this b
  apply PiTensorProduct.algHom_ext
  intro l
  apply AlgHom.ext
  intro a
  change disassemble (A := A) (k := k) j (omitTensor j (coord k A _ l a)) = includeRight (coord k A _ l a)
  rw [omitTensor_coord]
  unfold disassemble coord
  rw [evaluate_single,Fin.insertNth_apply_succAbove]
  rfl

theorem assemble_bijective : Function.Bijective (assemble (A := A) (k := k) j) := by
  have hl : (disassemble (A := A) (k := k) j).comp (assemble (A := A) (k := k) j) = AlgHom.id k _ := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro a
      change disassemble (A := A) (k := k) j (assemble (A := A) (k := k) j (includeLeft (S := k) a)) = includeLeft (S := k) a
      rw [assemble_left,disassemble_left]
    apply AlgHom.ext
    intro b
    change disassemble (A := A) (k := k) j (assemble (A := A) (k := k) j (includeRight b)) = includeRight b
    rw [assemble_right,disassemble_right]
  have hr : (assemble (A := A) (k := k) j).comp (disassemble (A := A) (k := k) j) = AlgHom.id k _ := by
    apply PiTensorProduct.algHom_ext
    intro l
    apply AlgHom.ext
    intro a
    change assemble (A := A) (k := k) j (disassemble (A := A) (k := k) j (coord k A _ l a)) = coord k A _ l a
    rcases j.eq_self_or_eq_succAbove l with rfl | ⟨t,rfl⟩
    · rw [disassemble_left,assemble_left]
    rw [← omitTensor_coord,disassemble_right,assemble_right]
  exact ⟨Function.LeftInverse.injective (g := disassemble (A := A) (k := k) j) (fun x => DFunLike.congr_fun hl x),
    Function.RightInverse.surjective (g := disassemble (A := A) (k := k) j) (fun x => DFunLike.congr_fun hr x)⟩

end
end ConjectureE.Transfer.Configuration.Marked
