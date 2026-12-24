import Transfer.RelativeImage

/-! Identification of the individual geometric factors of the relative restriction. -/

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
variable {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

local notation "E" => (splitEmbeddings (k := k) (K := K) (Ω := Ω))

variable (t : k)

omit [CharZero k] in
theorem at_over (Ω : Type) [Field Ω] [Algebra k Ω] (t : k) :
    (toBase k Ω ≫ atMap t) ≫ lineBase k = 𝟙 _ ≫ scalarMap (k := k) Ω := by
  rw [Category.assoc, Family.at_base, Category.comp_id, Category.id_comp]
  rfl

abbrev conjugateBase (t : k) (a : K →ₐ[k] Ω) :=
  branch (splitEmbeddings (k := k) (K := K) (Ω := Ω)) (𝟙 _) (toBase k Ω ≫ atMap t)
    (at_over Ω t) a

omit [CharZero K] in
theorem conjugate_eq (a : K →ₐ[k] Ω) :
    (fieldMap a ≫ atMap (algebraMap k K t)) ≫ (lineIso k K).hom = conjugateBase t a := by
  apply branch_unique
  · change _ ≫ ZeroCycle.projection K (lineBase k) = _
    rw [Category.assoc, Family.lineIso_fst, Category.assoc, (Family.at_cartesian k K t).w,
      ← Category.assoc]
    exact congrArg (· ≫ atMap t) (fieldMap_over a)
  · change _ ≫ ZeroCycle.structureMap K (lineBase k) = _
    rw [Category.assoc, Family.lineIso_snd, Category.assoc, Family.at_base,
      Category.comp_id, Category.id_comp, rho_eq]

omit [CharZero K] in
theorem conjugate_square (a : K →ₐ[k] Ω) :
    IsPullback (pullback.fst (parameterOver k A) (conjugateBase t a))
      (pullback.snd (parameterOver k A) (conjugateBase t a))
      A.f (fieldMap a ≫ atMap (algebraMap k K t)) := by
  have sq : IsPullback (𝟙 A.obj) A.f (parameterOver k A) (lineIso k K).hom :=
    IsPullback.of_horiz_isIso ⟨Category.id_comp _⟩
  refine IsPullback.of_right ?_ ?_ sq
  · rw [Category.comp_id, conjugate_eq]
    exact IsPullback.of_hasPullback _ _
  · apply (cancel_mono (lineIso k K).hom).mp
    rw [Category.assoc, Category.assoc, conjugate_eq]
    exact pullback.condition

open Classical in
theorem conjugate_value [IsProper p] (a : K →ₐ[k] Ω) (y : OverHom (fieldMap a) p) :
    value (A.out (algebraMap k K t)) y.val =
      mass (pullback.snd (parameterOver k A) (conjugateBase t a))
        (fun s => if s ≫ pullback.fst (parameterOver k A) (conjugateBase t a) ≫ A.g = y.val
          then 1 else 0) := by
  letI : Algebra K Ω := a.toRingHom.toAlgebra
  exact A.value_out (algebraMap k K t) _ _ (A.conjugate_square t a) ⟨y.val, y.property⟩

end Moving
end ConjectureE.Transfer.Weil.Relative
