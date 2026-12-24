import Transfer.SymmetricMarkedCharts
import ConjectureE.BrauerGeometry.QuotientAtlas
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! # The marked quotient is the product with the preceding symmetric power

For j in Fin (n+1), the quotient of X^(n+1) by the stabilizer of j is
X × Symⁿ X. The construction includes n = 0. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ProjectiveQuotient AffineSymmetricPower SymmetricPowerCharts
namespace ConjectureE.Transfer.Configuration.Marked
open Symmetric.Atlas
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 550000
set_option maxRecDepth 3100

variable {k : Type} [Field k] [CharZero k] {n : ℕ}
local notation "G" => (Set.univ : Set (Equiv.Perm (Fin n)))
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type} {X : Scheme} (p : X ⟶ Spec (.of k))
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    (j : Fin (n+1))
local notation "H" => stabilizer j
local notation "s" => quotientStructure p (i := i) G

theorem covered (x : (pullback p s).carrier) :
    ∃ U : ProjectiveChart i, x ∈ Set.range (chartInclusion p H U ≫ productMap p j) := by
  obtain ⟨y,hy⟩ := (unordered_surjective p (i := i) (ι := Fin n)).surj
    (pullback.snd p s x)
  let t (a : Option (Fin n)) : X := a.elim (pullback.fst p s x) (fun l => entry p l y)
  obtain ⟨U,hU⟩ := exists_chart_for_support (i := i) (𝟙 X) t
  refine ⟨U,?_⟩
  rw [(chart_image p j U).2]
  refine ⟨hU none,?_⟩
  change pullback.snd p s x ∈ Set.range (chartInclusion p G U)
  rw [← hy]
  obtain ⟨b,hb⟩ := (ordered_chart_range p U y).mpr (fun l => hU (some l))
  rw [← hb,← Scheme.Hom.comp_apply,← (unordered_square p U).w]
  exact ⟨_,rfl⟩

theorem overlap (U V : ProjectiveChart i) :
    Set.range (chartInclusion p H U ≫ productMap p j) ∩
      Set.range (chartInclusion p H V ≫ productMap p j) ⊆
        Set.range (chartInclusion p H (U ⊓ V) ≫ productMap p j) := by
  rw [(chart_image p j U).2,(chart_image p j V).2,(chart_image p j (U ⊓ V)).2]
  rintro x ⟨⟨a,b⟩,c,d⟩
  exact ⟨⟨a,c⟩,BrauerGeometry.Quotient.inclusion_overlap p G U V ⟨b,d⟩⟩

theorem productMap_isIso : IsIso (productMap p (i := i) j) :=
  iso_of_charts (productMap p (i := i) j) (chartInclusion p H)
    (fun _ _ h => colimit.hom_ext h)
    (fun h => ⟨chartMap p H h,BrauerGeometry.Quotient.inclusion_natural p H h⟩)
    (fun U => (chart_image p j U).1) (covered p j) (overlap p j)

/-- The isomorphism X^(n+1)/Hⱼ ≅ X × Symⁿ X of §3. -/
def productIso : globalQuotient p (i := i) H ≅ pullback p s :=
  letI := productMap_isIso p (i := i) j
  asIso (productMap p j)

@[reassoc] theorem productIso_fst :
    (productIso p (i := i) j).hom ≫ pullback.fst p s = ProjectiveQuotient.evaluation p j :=
  productMap_fst p j

@[reassoc] theorem productIso_snd :
    (productIso p (i := i) j).hom ≫ pullback.snd p s = residualTuple p j :=
  productMap_snd p j

theorem productIso_over :
    (productIso p (i := i) j).hom ≫ pullback.fst p s ≫ p = quotientStructure p H := by
  rw [productIso_fst_assoc,evaluation_over]

end
end ConjectureE.Transfer.Configuration.Marked
