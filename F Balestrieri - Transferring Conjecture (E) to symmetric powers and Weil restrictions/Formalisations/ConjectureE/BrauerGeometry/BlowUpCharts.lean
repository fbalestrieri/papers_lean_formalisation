import ConjectureE.BrauerGeometry.BlowUpSectionTests
import Hironaka.Scheme.BlowUp.Glue.GlobalCharts

/-! # A finite affine cover of the blow-up by generators of a common twist -/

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
local notation "I" => Fin (n+1)
local notation "L" => standardEquations j

namespace Generators
variable {j K} (P : Generators j K)
local notation "Y₀" => K.blowUp
local notation "π" => K.blowUpπ
local notation "J" => K.exceptionalDivisor
local notation "B" => (Fin (n+1) × P.T)

def chart (a : B) : (Y₀).affineOpens :=
  ⟨(blowUp.chart K (base j a.1) (P.a a.1 a.2)).opensRange,
    isAffineOpen_opensRange _⟩

theorem over_chart (a : B) : (P.chart a).val ≤ π ⁻¹ᵁ (base j a.1).val :=
  blowUp.range_chart_subset K _ _

theorem covers (x : K.blowUp) : ∃ a : B, x ∈ (P.chart a).val := by
  obtain ⟨i,hi⟩ := standard_covers (j ≫ projectiveStructure k n) j (π x)
  change π x ∈ Set.range ((base j i).property.fromSpec) at hi
  rw [IsAffineOpen.range_fromSpec] at hi
  have H := blowUp.iUnion_range_chart_of_span_eq K (base j i) (Set.range (P.a i)) (by
    rw [← Set.range_comp]
    exact P.span i)
  have he := H.ge (show x ∈ (π ⁻¹ᵁ (base j i).val : Set K.blowUp) from hi)
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := Set.mem_iUnion₂.mp he
  exact ⟨(i,t),ht⟩

/-- Multiplying by the base coordinates makes the affine loci of the
generators principal, even as the base chart varies. -/
def polynomial (i : I) (b : B) : Γ(X,base j i) :=
  (show Γ(X,base j i) from (L).s i b.1) * (P.a i b.2).val

theorem polynomial_mem (i : I) (b : B) : P.polynomial i b ∈ sections j K i :=
  Ideal.mul_mem_left _ _ (P.a i b.2).property

theorem polynomial_compatible (b : B) :
    (L).Compatible (1+P.deg) (fun i => P.polynomial i b) := by
  simpa only [pow_one,polynomial] using
    Equations.Compatible.mul (L) ((L).coord_compatible 1 b.1) (P.compatible b.2)

variable (x : K.blowUp) {i l : Fin (n+1)}

def value (hx : π x ∈ (base j i).val) : Γ(X,base j i) →+* (Y₀).presheaf.stalk x :=
  ((π).stalkMap x).hom.comp (X.presheaf.germ (base j i).val (π x) hx).hom

theorem value_mem (hx : π x ∈ (base j i).val) (a : sections j K i) :
    value x hx a.val ∈ (J).stalkIdeal x := by
  rw [exceptionalDivisor,stalkIdeal_comap,stalkIdeal_eq_map_germ _ (base j i) hx]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ a.property)

theorem unit_ratio (hx : π x ∈ (base j i).val) :
    IsUnit (value x hx ((L).s i l)) ↔ π x ∈ (base j l).val := by
  change IsUnit ((π).stalkMap x (X.presheaf.germ _ _ hx ((L).s i l))) ↔ _
  rw [isUnit_map_iff,← X.mem_basicOpen _ _ hx]
  have e : X.basicOpen ((L).s i l) = (base j i).val ⊓ (base j l).val :=
    localRatio_open (standardForm k i) (standardForm k l) j
  rw [e]
  exact and_iff_right hx

theorem value_change (hx : π x ∈ (base j i).val) (hy : π x ∈ (base j l).val) (b : B) :
    value x hx (P.polynomial i b) =
      value x hx ((L).s i l) ^ (1+P.deg) * value x hy (P.polynomial l b) := by
  let V := (L).U i ⊓ (L).U l
  let r : V.val ≤ (base j i).val := inf_le_left
  let t : V.val ≤ (base j l).val := inf_le_right
  have he : X.presheaf.map (homOfLE r).op (P.polynomial i b) =
      X.presheaf.map (homOfLE r).op ((L).s i l) ^ (1+P.deg) *
        X.presheaf.map (homOfLE t).op (P.polynomial l b) :=
    P.polynomial_compatible b i l inf_le_left inf_le_right
  have e := congrArg (X.presheaf.germ V.val (π x) ⟨hx,hy⟩) he
  rw [map_mul,map_pow,TopCat.Presheaf.germ_res_apply,
    TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply] at e
  have e' := congrArg ((π).stalkMap x) e
  rw [map_mul,map_pow] at e'
  exact e'

end Generators

end
end ConjectureE.BrauerGeometry.BlowUp
