import ConjectureE.BrauerGeometry.BlowUpCharts

/-! # Regular ratios of the global generators on each affine blow-up chart -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.SymmetricPowerCharts
namespace ConjectureE.BrauerGeometry.BlowUp
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3500

open ProjectiveSpace Scheme.IdealSheafData
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {n : ℕ} {X Y : Scheme.{0}}
    (j : X ⟶ Proj (projGrading k n)) [IsAffineHom j] (K : X.IdealSheafData)

namespace Generators
variable {j K} (P : Generators j K)
local notation "Y₀" => K.blowUp
local notation "π" => K.blowUpπ
local notation "J" => K.exceptionalDivisor
local notation "B" => (Fin (n+1) × P.T)

variable (x : K.blowUp) {i : Fin (n+1)}

theorem own_value (a : B) (h : π x ∈ (base j a.1).val) :
    x ∈ (P.chart a).val ↔
      (J).stalkIdeal x = Ideal.span {value x h (P.polynomial a.1 a)} := by
  have he : P.polynomial a.1 a = (P.a a.1 a.2).val := by
    unfold polynomial
    rw [Equations.diag,one_mul]
  rw [he]
  exact blowUp.mem_range_chart_iff K _ _ x h

theorem chart_iff (hx : π x ∈ (base j i).val) (a : B) :
    x ∈ (P.chart a).val ↔
      (J).stalkIdeal x = Ideal.span {value x hx (P.polynomial i a)} := by
  have aux (h : π x ∈ (base j a.1).val) :
      x ∈ (P.chart a).val ↔
        (J).stalkIdeal x = Ideal.span {value x hx (P.polynomial i a)} := by
    rw [P.own_value x a h,P.value_change x hx h a,
      Ideal.span_singleton_mul_left_unit (((unit_ratio x hx).mpr h).pow _)]
  constructor
  · intro h
    exact (aux (P.over_chart a h)).mp h
  intro h
  refine (aux ?_).mpr h
  rw [polynomial,map_mul,stalk_unit K x (value_mem x hx (P.a i a.2))] at h
  exact (unit_ratio x hx).mp h.1

def pull (a b : B) : Γ(Y₀,P.chart a) :=
  (π).appLE _ _ (P.over_chart a) (P.polynomial a.1 b)

theorem pull_germ (a b : B) (h : x ∈ (P.chart a).val) :
    (Y₀).presheaf.germ _ x h (P.pull a b) = value x (P.over_chart a h) (P.polynomial a.1 b) :=
  (π).germ_appLE_apply _ _ (P.over_chart a) h (P.over_chart a h) _

theorem divisor (a b : B) : P.pull a a ∣ P.pull a b := by
  apply section_dvd
  intro y h
  rw [P.pull_germ,P.pull_germ,← Ideal.mem_span_singleton,
    ← (P.own_value y a (P.over_chart a h)).mp h]
  exact value_mem y _ ⟨_,P.polynomial_mem a.1 b⟩

def ratio (a b : B) : Γ(Y₀,P.chart a) := (P.divisor a b).choose

theorem ratio_spec (a b : B) : P.pull a b = P.pull a a * P.ratio a b :=
  (P.divisor a b).choose_spec

theorem ratio_at (a b : B) (h : x ∈ (P.chart a).val) (hx : π x ∈ (base j i).val) :
    value x hx (P.polynomial i b) =
      value x hx (P.polynomial i a) * (Y₀).presheaf.germ _ x h (P.ratio a b) := by
  have he := congrArg ((Y₀).presheaf.germ _ x h) (P.ratio_spec a b)
  rw [map_mul,P.pull_germ,P.pull_germ] at he
  rw [P.value_change x hx (P.over_chart a h) b,P.value_change x hx (P.over_chart a h) a,
    he,mul_assoc]

theorem ratio_unit (a b : B) (h : x ∈ (P.chart a).val) :
    IsUnit ((Y₀).presheaf.germ _ x h (P.ratio a b)) ↔ x ∈ (P.chart b).val := by
  have hm := P.over_chart a h
  have he := (P.own_value x a hm).mp h
  rw [P.chart_iff x hm b,P.ratio_at x a b h hm,mul_comm,
    stalk_unit K x (value_mem x hm ⟨_,P.polynomial_mem a.1 a⟩)]
  exact (and_iff_left he).symm

theorem ratio_trans (a b c : B) (ha : x ∈ (P.chart a).val) (hb : x ∈ (P.chart b).val) :
    (Y₀).presheaf.germ _ x ha (P.ratio a b) *
      (Y₀).presheaf.germ _ x hb (P.ratio b c) =
      (Y₀).presheaf.germ _ x ha (P.ratio a c) := by
  have hm := P.over_chart a ha
  have hn := stalk_regular K x ((P.own_value x a hm).mp ha)
  apply (mul_cancel_left_mem_nonZeroDivisors hn).mp
  rw [← mul_assoc,← P.ratio_at x a b ha hm,← P.ratio_at x b c hb hm,← P.ratio_at x a c ha hm]

end Generators

end
end ConjectureE.BrauerGeometry.BlowUp
