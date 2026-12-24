import ConjectureE.BrauerGeometry.BlowUpRatios
import ConjectureE.SpreadCover.GenericLocalizations

/-! # Projectivity of blow-ups over a field -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.SymmetricPowerCharts

namespace ConjectureE.IntegralCharts
open SpreadCover ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} {k : Type} [Field k]
variable [IsAffineHom (pullback.diagonal (terminal.from X))]

local instance affineOpensInf : SemilatticeInf X.affineOpens :=
  Subtype.semilatticeInf fun _ _ h g => IsAffineOpen.inf h g

def rings (X : Scheme.{0}) [IsAffineHom (pullback.diagonal (terminal.from X))] : ChartRings X.affineOpens where
  ring U := .of Γ(X,U.val)
  res h := (X.presheaf.map (homOfLE (show _ ≤ _ from Subtype.coe_le_coe.mpr h)).op).hom
  res_id U := by
    change (X.presheaf.map (𝟙 _)).hom = _
    simp
  res_comp a b := by
    rw [← CommRingCat.hom_comp, ← X.presheaf.map_comp]
    rfl

def atlas (p : X ⟶ Spec (.of k)) : Atlas p (rings X) where
  inc U := IsAffineOpen.fromSpec U.property
  isOpen U := inferInstanceAs (IsOpenImmersion (IsAffineOpen.fromSpec U.property))
  restrict {V U} h :=
    IsAffineOpen.map_fromSpec U.property V.property (homOfLE (show V.val ≤ U.val from h)).op
  overlap U V := by
    change Set.range (IsAffineOpen.fromSpec U.property) ∩ Set.range (IsAffineOpen.fromSpec V.property) ⊆
      Set.range (IsAffineOpen.fromSpec (U ⊓ V : X.affineOpens).property)
    simp only [IsAffineOpen.range_fromSpec]
    exact Set.Subset.rfl
  c U := (Spec.preimage (IsAffineOpen.fromSpec U.property ≫ p)).hom
  «over» U := (Spec.map_preimage _).symm

end
end ConjectureE.IntegralCharts

namespace ConjectureE.BrauerGeometry.BlowUp
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3500

open ProjectiveSpace Scheme.IdealSheafData
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {n : ℕ} {X : Scheme.{0}}
    (j : X ⟶ Proj (projGrading k n)) [IsAffineHom j] (K : X.IdealSheafData)

namespace Generators
variable {j K} (P : Generators j K)
local notation "Y₀" => K.blowUp
local notation "B" => (Fin (n+1) × P.T)

theorem ratio_diag (a : B) : P.ratio a a = 1 := by
  apply TopCat.Presheaf.section_ext (Y₀).sheaf
  intro x hx
  have hm := P.over_chart a hx
  have hr := stalk_regular K x ((P.own_value x a hm).mp hx)
  rw [map_one]
  apply (mul_cancel_left_mem_nonZeroDivisors hr).mp
  rw [mul_one]
  exact (P.ratio_at x a a hx hm).symm

theorem ratio_open (a b : B) :
    (Y₀).basicOpen (P.ratio a b) = (P.chart a).val ⊓ (P.chart b).val := by
  ext x
  constructor
  · intro h
    have hx := (Y₀).basicOpen_le _ h
    exact ⟨hx,(P.ratio_unit x a b hx).mp (((Y₀).mem_basicOpen _ _ hx).mp h)⟩
  rintro ⟨ha,hb⟩
  exact ((Y₀).mem_basicOpen _ _ ha).mpr ((P.ratio_unit x a b ha).mpr hb)

theorem ratio_cocycle (a b c : B) {V : (Y₀).Opens}
    (ha : V ≤ (P.chart a).val) (hb : V ≤ (P.chart b).val) :
    (Y₀).presheaf.map (homOfLE ha).op (P.ratio a b) *
      (Y₀).presheaf.map (homOfLE hb).op (P.ratio b c) =
      (Y₀).presheaf.map (homOfLE ha).op (P.ratio a c) := by
  apply TopCat.Presheaf.section_ext (Y₀).sheaf
  intro x hx
  change (Y₀).presheaf.germ V x hx (_ * _) = (Y₀).presheaf.germ V x hx _
  rw [map_mul,TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply,
    TopCat.Presheaf.germ_res_apply]
  exact P.ratio_trans x a b c (ha hx) (hb hx)

open ConjectureE.IntegralCharts
attribute [local instance] affineOpensInf
variable [IsAffineHom (pullback.diagonal (terminal.from K.blowUp))]

def equations : Equations (rings K.blowUp) B where
  U := P.chart
  s := P.ratio
  diag := P.ratio_diag
  cocycle a b c _ ha hb := P.ratio_cocycle a b c ha hb
  loc a b V ha := by
    let s := (Y₀).presheaf.map (homOfLE (show V.val ≤ (P.chart a).val from ha)).op
      (P.ratio a b)
    have he : V.val ⊓ (P.chart b).val = (Y₀).basicOpen s := by
      dsimp only [s]
      rw [Scheme.basicOpen_res,P.ratio_open,← inf_assoc,
        inf_eq_left.mpr (show V.val ≤ (P.chart a).val from ha)]
    exact (show IsAffineOpen V.val from V.property).isLocalization_of_eq_basicOpen s
      (homOfLE (show V.val ⊓ (P.chart b).val ≤ V.val from inf_le_left)) he

include P in
theorem projective (q : X ⟶ Spec (.of k)) [IsProper (K.blowUpπ ≫ q)] :
    ProjectiveOver (K.blowUpπ ≫ q) := by
  apply (atlas (K.blowUpπ ≫ q)).projective P.equations
  intro x
  obtain ⟨a,ha⟩ := P.covers x
  refine ⟨a,?_⟩
  change x ∈ Set.range (P.chart a).property.fromSpec
  rw [IsAffineOpen.range_fromSpec]
  exact ha

end Generators

/-- Blowing up any ideal sheaf on a projective scheme over a field gives
a projective scheme, also for singular or nonreduced centres. -/
theorem projective (q : X ⟶ Spec (.of k)) (h : ProjectiveOver q) (K : X.IdealSheafData) :
    ProjectiveOver (K.blowUpπ ≫ q) := by
  haveI := ProjectiveOver.proper q h
  haveI := LocallyOfFiniteType.isLocallyNoetherian q
  haveI := blowUp.isProper_π K
  haveI : IsSeparated (terminal.from K.blowUp) := by
    rw [← terminal.comp_from (K.blowUpπ ≫ q)]
    infer_instance
  obtain ⟨n,j,hj,_⟩ := h
  obtain ⟨P⟩ := generators j K
  exact P.projective q

end
end ConjectureE.BrauerGeometry.BlowUp
