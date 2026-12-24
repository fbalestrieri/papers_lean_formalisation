import ConjectureEGeometry.ReducedCyclePoint
import Mathlib.RingTheory.Invariant.Basic

/-! # The marked affine symmetric-power correspondence

The stabilizer of one index acts on the coordinate tensor power. Its fixed
ring contains the symmetric invariants and the functions of the marked
coordinate. These two inclusions define the forgetful and evaluation maps.
-/
open AlgebraicGeometry CategoryTheory
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u
variable (k A : Type u) [Field k] [CommRing A] [Algebra k A] (ι : Type) [Fintype ι] [DecidableEq ι]

abbrev coord (i : ι) : A →ₐ[k] ProductAlgebra k A ι :=
  PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι => A) i

@[simp] theorem permute_coord (σ : Equiv.Perm ι) (i : ι) (a : A) :
    permute σ (coord k A ι i a) = coord k A ι (σ i) a := evaluate_single _ _ _

theorem permute_one : permute (k := k) (A := A) (1 : Equiv.Perm ι) = AlgHom.id _ _ := by
  apply PiTensorProduct.algHom_ext
  intro i
  exact AlgHom.ext (fun a => permute_coord k A ι 1 i a)

theorem permute_mul (σ τ : Equiv.Perm ι) :
    permute (k := k) (A := A) (σ * τ) = (permute σ).comp (permute τ) := by
  apply PiTensorProduct.algHom_ext
  intro i
  apply AlgHom.ext
  intro a
  change permute (σ * τ) (coord k A ι i a) = permute σ (permute τ (coord k A ι i a))
  rw [permute_coord, permute_coord, permute_coord]
  rfl

/-- The factor permutations act by ring automorphisms. -/
instance permutationAction : MulSemiringAction (Equiv.Perm ι) (ProductAlgebra k A ι) where
  smul σ a := permute σ a
  one_smul a := DFunLike.congr_fun (permute_one k A ι) a
  mul_smul σ τ a := DFunLike.congr_fun (permute_mul k A ι σ τ) a
  smul_zero σ := map_zero (permute σ)
  smul_add σ := map_add (permute σ)
  smul_one σ := map_one (permute σ)
  smul_mul σ := map_mul (permute σ)

instance permutationInvariant : Algebra.IsInvariant (invariantRing k A ι) (ProductAlgebra k A ι) (Equiv.Perm ι) where
  isInvariant a h := ⟨⟨a, h⟩, rfl⟩

/-- A finite family of generators for the tensor power is obtained by taking
the given generators of A in each coordinate. -/
theorem finiteType_product [Algebra.FiniteType k A] : Algebra.FiniteType k (ProductAlgebra k A ι) := by
  classical
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType k A from inferInstance).out
  let t := Finset.univ.biUnion (fun i : ι => s.image (coord k A ι i))
  let D := Algebra.adjoin k (t : Set (ProductAlgebra k A ι))
  have inD (i : ι) : (coord k A ι i).range ≤ D := by
    rw [← Algebra.map_top, ← hs, AlgHom.map_adjoin]
    apply Algebra.adjoin_le
    rintro _ ⟨a, ha, rfl⟩
    exact Algebra.subset_adjoin (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩)
  let f := evaluate (fun i => (coord k A ι i).codRestrict D (fun a => inD i ⟨a,rfl⟩))
  have eq : D.val.comp f = AlgHom.id k _ := by
    apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    intro a
    change (f (coord k A ι i a)).val = _
    dsimp only [f]
    rw [coord, evaluate_single]
    rfl
  refine ⟨⟨t, eq_top_iff.mpr (fun x _ => ?_)⟩⟩
  have hx := (f x).property
  have he : (f x).val = x := DFunLike.congr_fun eq x
  exact he ▸ (show (f x).val ∈ D from hx)

/-- Functions invariant under permutations which keep the marked index fixed. -/
def markedRing (i : ι) : Subalgebra k (ProductAlgebra k A ι) where
  carrier := {a | ∀ σ : Equiv.Perm ι, σ i = i → permute σ a = a}
  mul_mem' ha hb σ h := by rw [map_mul, ha σ h, hb σ h]
  add_mem' ha hb σ h := by rw [map_add, ha σ h, hb σ h]
  algebraMap_mem' r σ _ := (permute σ).commutes r

def forgetMark (i : ι) : invariantRing k A ι →ₐ[k] markedRing k A ι i :=
  Subalgebra.inclusion (fun _ hx σ _ => hx σ)

def markedCoordinate (i : ι) : A →ₐ[k] markedRing k A ι i :=
  (coord k A ι i).codRestrict _ (fun a σ h => (permute_coord k A ι σ i a).trans (congrArg (fun j => coord k A ι j a) h))

/-- The morphism of affine schemes that forgets the marking. -/
def markedProjection (i : ι) : Spec (.of (markedRing k A ι i)) ⟶ Spec (.of (invariantRing k A ι)) :=
  Spec.map (CommRingCat.ofHom (forgetMark k A ι i).toRingHom)

def markedPointMap (i : ι) : Spec (.of (markedRing k A ι i)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (markedCoordinate k A ι i).toRingHom)

end
end ConjectureEGeometry.AffineSymmetricPower
