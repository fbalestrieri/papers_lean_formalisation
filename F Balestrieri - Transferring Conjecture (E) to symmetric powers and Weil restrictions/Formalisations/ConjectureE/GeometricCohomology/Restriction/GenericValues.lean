import ConjectureE.GeometricCohomology.Restriction.RationalEquation
import ConjectureE.GeometricCohomology.Restriction.Coords

/-! # Specialization of projective values and homogeneous fractions -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

open Cartan CategoryTheory.Limits ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
  {i : Y ⟶ X} {F : MvPolynomial (Fin (n+1)) ℂ} {ι : Type}

local notation "Idx" => Fin (n+1)
local notation "Poly" => MvPolynomial Idx ℂ
variable (hj : j ≫ projectiveStructure ℂ n = p) {l t : Fin (n+1)} {k : ℕ}

open Adjunction
open MvPolynomial hiding support
variable {hj} {x : Pt p}

theorem in_patch (hl : x ∈ patch hj l) :
    j (support x) ∈ Proj.basicOpen (projGrading ℂ n) (MvPolynomial.X l) := by
  change (morphism x ≫ j) (IsLocalRing.closedPoint ℂ) ∈ _
  rw [ratio_point hl]
  change IsLocalRing.closedPoint ℂ ∈ affinePoint (RingHom.id ℂ) (fun b => ratio hj l b x)
    l (ratio_self _ _ _) ⁻¹ᵁ Proj.basicOpen (projGrading ℂ n) (MvPolynomial.X l)
  rw [affinePoint_homogeneous _ _ _ _ Nat.zero_lt_one (isHomogeneous_X ℂ l),
    eval₂Hom_X',ratio_self]
  exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one

theorem stalk_value (hl : x ∈ patch hj l) (s : Coords j (support x) l) (F : Poly) :
    value hj l F x = (Scheme.stalkClosedPointTo (morphism x)).hom (s.ev F) :=
  value_chart (A := X.presheaf.stalk (support x)) hl s.represents
    (Scheme.Spec_stalkClosedPointTo_fromSpecStalk _).symm

theorem value_ne_iff (hl : x ∈ patch hj l) (hd : 0 < d) (hF : F.IsHomogeneous d) :
    value hj l F x ≠ 0 ↔ j (support x) ∈ Proj.basicOpen (projGrading ℂ n) F := by
  change _ ↔ (morphism x ≫ j) (IsLocalRing.closedPoint ℂ) ∈ _
  rw [ratio_point hl]
  change _ ↔ IsLocalRing.closedPoint ℂ ∈ affinePoint (RingHom.id ℂ) (fun b => ratio hj l b x)
    l (ratio_self _ _ _) ⁻¹ᵁ Proj.basicOpen (projGrading ℂ n) F
  rw [affinePoint_homogeneous _ _ _ _ hd hF]
  exact isUnit_iff_ne_zero.symm.trans IsLocalRing.notMem_maximalIdeal.symm

variable [AlgebraicGeometry.IsIntegral X]
local notation "η" => genericPoint X

theorem generic_eval (s : Coords j η l) {z : X} (t : Coords j z l) (F : Poly) :
    algebraMap (X.presheaf.stalk z) X.functionField (t.ev F) = s.ev F :=
  s.spec_ev t ((genericPoint_spec X).specializes (Set.mem_univ _)) _

theorem unit_ratio_generic {b : Idx} (s : Coords j η l) (t : Coords j η b) : s.v b ≠ 0 := by
  intro he
  have h := t.scale s l
  rw [s.pivot,he,zero_mul] at h
  exact one_ne_zero h

theorem generic_coords [IsClosedImmersion j] (hl : x ∈ patch hj l) :
    Nonempty (Coords j η l) :=
  Coords.exists_coords (((genericPoint_spec X).specializes
    (Set.mem_univ (support x))).mem_open
      ((Proj.basicOpen _ _).isOpen.preimage j.continuous) (in_patch hl))

theorem generic_nonzero [IsClosedImmersion j] (s : Coords j η l)
    (hF : F.IsHomogeneous d) (hn : Nonvanishing hj F) : s.ev F ≠ 0 := by
  obtain ⟨a,x,hx,h⟩ := hn
  obtain ⟨u⟩ := generic_coords hx
  obtain ⟨t⟩ := Coords.exists_coords (in_patch hx)
  rw [stalk_value hx t] at h
  have ht : t.ev F ≠ 0 := fun he => h (by rw [he,map_zero])
  have hu : u.ev F ≠ 0 := by
    rw [← generic_eval u t]
    exact fun he => ht (IsFractionRing.injective _ X.functionField (he.trans (map_zero _).symm))
  rw [u.scale_ev s hF]
  exact mul_ne_zero (pow_ne_zero _ (unit_ratio_generic s u)) hu

theorem nonzero_generic [LocallyOfFiniteType p] (hj : j ≫ projectiveStructure ℂ n = p)
    (s : Coords j η l) (hF : F.IsHomogeneous d) (hn : s.ev F ≠ 0) : Nonvanishing hj F := by
  let Q : Poly := F * MvPolynomial.X l
  have hQ : Q.IsHomogeneous (d+1) := hF.mul (isHomogeneous_X _ _)
  let W := (j ⁻¹ᵁ Proj.basicOpen (projGrading ℂ n) Q)
  have he : η ∈ W := by
    change j η ∈ Proj.basicOpen (projGrading ℂ n) Q
    rw [s.mem (by omega) hQ,isUnit_iff_ne_zero]
    simpa [Q,Coords.ev,s.pivot] using hn
  obtain ⟨x,hx,h⟩ := Jet.point_in p W.isOpen.isLocallyClosed ⟨η,he⟩
  let y : Pt p := ⟨x,hx⟩
  obtain ⟨a,ha⟩ := patch_cover hj y
  have hv := (value_ne_iff ha (by omega) hQ).mpr h
  refine ⟨a,y,ha,fun hz => hv ?_⟩
  change value hj a (F * MvPolynomial.X l) y = 0
  unfold value at hz ⊢
  rw [map_mul,hz,zero_mul]

end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
