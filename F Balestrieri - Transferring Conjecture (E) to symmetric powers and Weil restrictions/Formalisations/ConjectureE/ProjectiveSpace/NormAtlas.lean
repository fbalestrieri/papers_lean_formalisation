import ConjectureE.ProjectiveSpace.LinearCharts
import ConjectureEGeometry.WeilGlobalCounit

/-! # Norms of the equations for affine charts of a Weil restriction -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry SymmetricPowerCharts ProjectiveWeil WeilAffine
open ConjectureEGeometry.ProjectiveQuotient (sections restriction restriction_id restriction_comp)
open scoped TensorProduct
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k K)

section Norm
variable {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {R : Type} [CommRing R] [Algebra k R]

theorem normValue_eq (x : K ⊗[k] R) :
    normValue b x = Algebra.norm R (Algebra.TensorProduct.comm k K R x) := by
  rw [normValue, Algebra.norm_eq_matrix_det (b.baseChange R)]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp [mulMatrix, coeff, map_mul]

theorem norm_one : chartNorm b (1 : A) = 1 := by
  have h : universalValue b A 1 = 1 := (universalValue b A).toRingHom.map_one
  rw [chartNorm, h, normValue_eq, map_one, map_one]

theorem norm_mul (x y : A) : chartNorm b (x*y) = chartNorm b x * chartNorm b y := by
  simp only [chartNorm, normValue_eq, map_mul]

theorem norm_restrict (f : A →ₐ[K] B) (x : A) :
    restrictionMap b f (chartNorm b x) = chartNorm b (f x) := by
  rw [chartNorm, normValue_changeAlgebra, chartNorm]
  have he : (changeAlgebra (restrictionMap b f)).comp (universalValue b A) =
      (universalValue b B).comp f := by
    rw [universalValue, ← affinePoints_natural, AlgHom.comp_id, restrictionMap,
      Equiv.apply_symm_apply]
  exact congrArg (normValue b) (DFunLike.congr_fun he x)

end Norm

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K))

def weilRings : ChartRings (ProjectiveChart i) where
  ring U := .of (affineRing b (sections p U))
  res h := (restrictionMap b (restriction p h)).toRingHom
  res_id U := by
    rw [restriction_id, restrictionMap_id]
    rfl
  res_comp a c := by
    rw [restriction_comp p a c, restrictionMap_comp]
    rfl

variable {i} {I : Type}

def normEquations (L : Equations (projectiveRings i) I) :
    Equations (weilRings b p i) I where
  U := L.U
  s j k := chartNorm b (A := sections p (L.U j)) (L.s j k)
  diag j := by rw [L.diag]; exact norm_one b
  cocycle j k l V hj hk := by
    change restrictionMap b (restriction p hj) (chartNorm b (L.s j k)) *
      restrictionMap b (restriction p hk) (chartNorm b (L.s k l)) =
      restrictionMap b (restriction p hj) (chartNorm b (L.s j l))
    rw [norm_restrict, norm_restrict, norm_restrict, ← norm_mul]
    exact congrArg (chartNorm b (A := sections p V)) (L.cocycle j k l hj hk)
  loc j k V hj := by
    let a : sections p (L.U j) := L.s j k
    change @IsLocalization.Away _ _
      (restrictionMap b (restriction p hj) (chartNorm b a))
      (affineRing b (sections p (V ⊓ L.U k))) _
      (restrictionMap b (restriction p (inf_le_left : V ⊓ L.U k ≤ V))).toRingHom.toAlgebra
    rw [norm_restrict]
    exact restrictionMap_localization b (restriction p (inf_le_left : V ⊓ L.U k ≤ V))
      (restriction p hj a) (L.loc j k hj)

variable [IsClosedImmersion i]

theorem inclusion_natural {V U : ProjectiveChart i} (h : V ≤ U) :
    chartMap b p h ≫ chartInclusion b p U = chartInclusion b p V :=
  colimit.w (diagram b p) (homOfLE h)

theorem inclusion_overlap (U V : ProjectiveChart i) :
    Set.range (chartInclusion b p U) ∩ Set.range (chartInclusion b p V) ⊆
      Set.range (chartInclusion b p (U ⊓ V)) := by
  rintro _ ⟨⟨x,rfl⟩,y,hy⟩
  obtain ⟨W,a,c,z,hz,_⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram b p)).mp hy.symm
  let h := le_inf (leOfHom a) (leOfHom c)
  refine ⟨chartMap b p h z, ?_⟩
  have eq := (inclusion_natural b p h).trans (inclusion_natural b p (leOfHom a)).symm
  exact (congrArg (fun m : chartObj b p W ⟶ gluedScheme b p (i := i) => m z) eq).trans
    (congrArg (chartInclusion b p U) hz)

def weilAtlas :
    Atlas (structureMap b p (i := i)) (weilRings b p i) where
  inc := chartInclusion b p
  isOpen U := chartInclusion_open b p U
  restrict _ := inclusion_natural b p _
  overlap := inclusion_overlap b p
  c U := algebraMap k (affineRing b (sections p U))
  over U := chart_structure b p U

end
end ConjectureE.ProjectiveSpace
