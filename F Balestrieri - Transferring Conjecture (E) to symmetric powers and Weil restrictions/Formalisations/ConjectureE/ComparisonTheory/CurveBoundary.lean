import ConjectureE.Gabber.DimensionLayers
import ConjectureE.ComparisonTheory.TransferPoints

/-! # Finiteness of the boundary on a complex algebraic curve -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

open AlgebraicGeometry CategoryTheory.Limits ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T U V W : Scheme.{0}} {p : X ⟶ Spec CField}
    {q : Y ⟶ Spec CField} {m n : ℕ}

open TopologicalSpace Order Gabber.Twist

attribute [local instance 10] specializationOrder in
theorem finite_boundary [NoetherianSpace X] [AlgebraicGeometry.IsIntegral X]
    (hd : topologicalKrullDim X = 1) (U : X.Opens) (hU : (U : Set X).Nonempty) :
    (U : Set X)ᶜ.Finite := by
  rw [topologicalKrullDim,krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))] at hd
  have hh : height (genericPoint X) ≤ 1 := by
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_one,← hd]
    exact height_le_krullDim _
  have hu : genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
    (by simpa using hU)
  have he (x : X) (hx : x ∉ U) : height x < ↑(0+1 : ℕ) := by
    have hl : x < genericPoint X := lt_of_le_of_ne (Scheme.le_iff_specializes.mpr
      ((genericPoint_spec X).specializes (Set.mem_univ _))) (fun e => hx (e.symm ▸ hu))
    simp only [zero_add,Nat.cast_one]
    exact (height_strictMono hl (lt_of_le_of_lt ((height_mono hl.le).trans hh)
      (by simp))).trans_le hh
  have H : Below ⊤ U (0+1) := fun x _ hx => he x hx
  refine H.finite.subset fun x hx => ⟨trivial,hx,?_⟩
  apply le_antisymm _ (by simp)
  have h := he x hx
  rw [Nat.cast_add,Nat.cast_one,ENat.lt_coe_add_one_iff] at h
  exact h

theorem in_open (i : Y ⟶ X) [IsOpenImmersion i] (hi : i ≫ p = q) (x : Pt p) :
    x ∈ Set.range (overMap i hi) ↔ support x ∈ Set.range i := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨support y,rfl⟩
  intro h
  have H : Set.range (morphism x) ⊆ Set.range i := by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
    exact h
  rw [overMap_range]
  exact ⟨IsOpenImmersion.lift i (morphism x) H,IsOpenImmersion.lift_fac _ _ H⟩

theorem finite_holes (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 1 p]
    [QuasiCompact p] [AlgebraicGeometry.IsIntegral X]
    (i : Y ⟶ X) [IsOpenImmersion i] (hi : i ≫ p = q) [Nonempty Y] :
    (Set.range (overMap i hi))ᶜ.Finite := by
  haveI := SmoothOfRelativeDimension.smooth 1 p
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  haveI := QuasiCompact.compactSpace_of_compactSpace p
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have hd : topologicalKrullDim X = 1 := by simpa using SmoothDimension.field_dimension (n := 1) p
  have h := finite_boundary hd i.opensRange (by rw [Scheme.Hom.coe_opensRange]; exact Set.range_nonempty i)
  rw [Scheme.Hom.coe_opensRange] at h
  exact (h.preimage (Transfer.support_injective p).injOn).subset fun x hx h =>
    hx ((in_open i hi x).mpr h)

end
end ConjectureE.ComparisonTheory.Curve
