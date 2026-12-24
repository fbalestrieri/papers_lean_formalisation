import Transfer.RelativeFiber
import Transfer.RelativeFinite

/-! Mapping the relative restriction to the projective Weil restriction. -/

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

abbrev parameterOver (k : Type) [Field k] [Algebra k K] (A : Moving p) :
    A.obj ⟶ scalarExtension K (lineBase k) := A.f ≫ (lineIso k K).hom

variable (R : Model (lineBase k) (parameterOver k A))

omit [CharZero k] [CharZero K] [Module.Finite k K] in
theorem ev_base : (R.ev ≫ A.g) ≫ p = extensionStructure K (R.r ≫ lineBase k) := by
  rw [Category.assoc, A.comm, ← Family.lineIso_snd k K, ← Category.assoc A.f,
    ← Category.assoc R.ev]
  change (R.ev ≫ parameterOver k A) ≫ extensionStructure K (lineBase k) = _
  rw [R.triangle, relativeMap_structure]

def imagePoint : OverHom (R.r ≫ lineBase k) W :=
  (pointsEquiv b p (i := j) (R.r ≫ lineBase k)).symm ⟨R.ev ≫ A.g, ev_base A R⟩

def imageFamily : Moving W where
  obj := R.obj
  f := R.r
  finite := (finite_flat R).1
  flat := (finite_flat R).2
  g := (imagePoint b j A R).val
  comm := (imagePoint b j A R).property

omit [CharZero k] [Module.Finite k K] in
theorem image_eval :
    relativeMap K W (imagePoint b j A R).val (imagePoint b j A R).property ≫ ε =
      R.ev ≫ A.g :=
  congrArg Subtype.val ((pointsEquiv b p (i := j) (R.r ≫ lineBase k)).apply_symm_apply _)

variable {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

local notation "E" => (splitEmbeddings (k := k) (K := K) (Ω := Ω))

theorem image_tuple (t : T ⟶ Spec (.of Ω)) (x : T ⟶ R.obj)
    (hx : x ≫ R.r ≫ lineBase k = t ≫ scalarMap (k := k) Ω)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = 𝟙 _)
    (z : Points W Ω) (hz : z.val = s ≫ x ≫ (imagePoint b j A R).val)
    (a : K →ₐ[k] Ω) :
    (tuple b p j z a).val = s ≫ branch E t x hx a ≫ R.ev ≫ A.g := by
  have he : insert b p j z a = (s ≫ branch E t x hx a) ≫
      relativeMap K W (imagePoint b j A R).val (imagePoint b j A R).property := by
    apply pullback.hom_ext
    · change _ = (_ ≫ _) ≫ extensionProjection K W
      rw [Category.assoc, relativeMap_projection, Category.assoc, branch_projection_assoc]
      exact (pullback.lift_fst ..).trans hz
    · change _ = (_ ≫ _) ≫ extensionStructure K W
      rw [Category.assoc, relativeMap_structure, Category.assoc, branch_structure,
        ← Category.assoc s, hs, Category.id_comp, rho_eq]
      exact pullback.lift_snd ..
  rw [tuple_apply, he, Category.assoc, image_eval, Category.assoc]

end Moving
end ConjectureE.Transfer.Weil.Relative
