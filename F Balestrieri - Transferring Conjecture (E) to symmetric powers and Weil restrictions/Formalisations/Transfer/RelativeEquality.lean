import Transfer.RelativeComponents
import Transfer.ExteriorCycles
import Transfer.WeilScalar

/-! # The norm of the fibre is the fibre of the relative norm

Split the geometric fibre by the embeddings of K and evaluate its fundamental
cycle. The tuple equivalence converts equality of image points into one
condition on each factor. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveWeil
open WeilAffine ZeroCycles WeilEvaluation
open scoped TensorProduct
noncomputable section

namespace ConjectureE.Transfer.Weil.Relative

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {Z D Y T S U : Scheme.{0}}

open ConjectureE.Weil
open ZeroCycle (toBase)
open Family (lineBase atMap lineIso)
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Moving

variable [CharZero k] [CharZero K] [Module.Finite k K] {ι σ : Type}
  [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} {p : X ⟶ Spec (.of K)}
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]
  (A : Moving p)

local notation "W" => structureMap b p (i := j)
local notation "ε" => evaluation b p (i := j)
local notation "d₀" => lineBase k

variable (R : Model (lineBase k) (parameterOver k A))
variable {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

local notation "E" => (splitEmbeddings (k := k) (K := K) (Ω := Ω))

open scoped Classical

variable {n : ℕ} (α : Fin n ≃ (K →ₐ[k] Ω))

theorem tuple_indicator (z y : Points W Ω) :
    (if z.val = y.val then (1 : ℤ) else 0) =
      ∏ i : Fin n, if (tuple b p j z (α i)).val = (tuple b p j y (α i)).val
        then (1 : ℤ) else 0 := by
  by_cases h : z.val = y.val
  · have e := Subtype.ext h
    subst z
    simp
  rw [if_neg h]
  symm
  have hn : ¬ ∀ i, (tuple b p j z (α i)).val = (tuple b p j y (α i)).val := by
    intro he
    apply h
    apply congrArg Subtype.val
    apply (tuple b p j).injective
    funext a
    obtain ⟨i, rfl⟩ := α.surjective a
    exact Subtype.ext (he i)
  obtain ⟨i, hi⟩ := not_forall.mp hn
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

variable [IsProper p] (t : k)

include α in
theorem value_image (y : Points W Ω) :
    value ((imageFamily b j A R).out t) y.val =
      ∏ a : K →ₐ[k] Ω, value (A.out (algebraMap k K t)) (tuple b p j y a).val := by
  let c := fun i => conjugateBase t (α i)
  let f := parameterOver k A
  let B := parts f c
  let Q := total f c
  let H := imageFamily b j A R
  letI : ∀ i, IsFinite (B i).hom := fun i =>
    inferInstanceAs (IsFinite (pullback.snd f (c i)))
  letI : ∀ i, Flat (B i).hom := fun i => inferInstanceAs (Flat (pullback.snd f (c i)))
  letI : IsFinite Q.hom := finite_product B
  obtain ⟨x, hx, hw⟩ := product_square E R (𝟙 _) (toBase k Ω ≫ atMap t) (at_over Ω t) α
  have sq : IsPullback x Q.hom H.f (toBase k Ω ≫ atMap t) := hx
  let w : ∀ i, (Spec (.of Ω) ⟶ (B i).left) → ℤ := fun i s =>
    if s ≫ pullback.fst f (c i) ≫ A.g = (tuple b p j y (α i)).val then 1 else 0
  calc
    _ = mass Q.hom (fun s => if s ≫ x ≫ H.g = y.val then 1 else 0) :=
      H.value_out t x Q.hom sq y
    _ = mass Q.hom (fun s => ∏ i, w i (s ≫ (AuxiliaryProduct.projection B i).left)) := by
      apply mass_ext
      intro s
      have hs : s.val ≫ (Q.hom ≫ 𝟙 _) = 𝟙 _ := by
        rw [Category.comp_id]
        exact s.property.trans (ZeroCycle.toBase_self Ω)
      have hd : x ≫ R.r ≫ lineBase k = (Q.hom ≫ 𝟙 _) ≫ scalarMap (k := k) Ω := by
        rw [← Category.assoc, hx.w, Category.assoc, at_over Ω t, Category.assoc]
      let z : Points W Ω := ⟨s.val ≫ x ≫ H.g, by
        rw [Category.assoc, Category.assoc, H.comm, ← Category.assoc x, sq.w,
          Category.assoc Q.hom, Category.assoc, Family.at_base, Category.comp_id,
          ← Category.assoc, s.property.trans (ZeroCycle.toBase_self Ω), Category.id_comp]⟩
      refine (tuple_indicator b j α z y).trans ?_
      apply Finset.prod_congr rfl
      intro i _
      have he := image_tuple b j A R _ x hd s.val hs z rfl (α i)
      rw [← Category.assoc (branch ..), hw i] at he
      rw [he]
      unfold w leg
      simp only [Category.assoc]
      rfl
    _ = ∏ i, mass (B i).hom (w i) := mass_product B w
    _ = _ := by
      refine Fintype.prod_equiv α _ _ (fun i => ?_)
      exact (A.conjugate_value t (α i) (tuple b p j y (α i))).symm

/-- Compatibility at every parameter, before passing to the Chow quotient. -/
theorem out_image :
    (imageFamily b j A R).out t = transfer b p j (A.out (algebraMap k K t)) := by
  apply ext_value W (AlgebraicClosure k)
  intro y
  rw [value_transfer]
  exact value_image b j A R (Fintype.equivFin _).symm t y

end Moving
end ConjectureE.Transfer.Weil.Relative
