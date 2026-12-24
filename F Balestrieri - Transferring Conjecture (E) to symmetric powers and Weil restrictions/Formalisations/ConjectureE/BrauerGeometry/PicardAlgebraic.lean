import ConjectureE.BrauerGeometry.PicardTwist
import ConjectureE.BrauerGeometry.PicardUnit

/-! # Algebraizing a nowhere vanishing analytic section -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Picard
open Infinitesimal SheafLift SheafLift.Purity TopologicalSpace ChowFiniteOrder Divisor
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 890000
set_option maxRecDepth 3500

variable {X Y S T V U : Scheme.{0}} {k K F L σ : Type} [Field k] [Field K] [Field F] [Field L]

open ConjectureEGeometry.ComplexPoints ConjectureEGeometry.AuxiliaryTopology
open GeometricCohomology GeometricCohomology.Jet.Analytification Lefschetz.Cartan Lefschetz.Analytic
open Topology Filter Hypersurface
open Pic.Frame

variable {p : X ⟶ Spec CField} {z : Pic.Rep X} {A B : Pic.Frame z}

open AuxiliaryProduct ProjectiveSpace GeometricCohomology.Adjunction
open MvPolynomial hiding support
attribute [local instance] MvPolynomial.gradedAlgebra

variable [IsIntegral X] {m n d r : ℕ} {j : X ⟶ Proj (projGrading ℂ n)}
    {hj : j ≫ projectiveStructure ℂ n = p}
local notation "η" => genericPoint X
variable {l a : Fin (n+1)}

theorem algebraic_triviality (m : ℕ) [SmoothOfRelativeDimension m p]
    [IsClosedImmersion j] [IsProper p] [PreconnectedSpace (Pt p)]
    [∀ t : X, UniqueFactorizationMonoid (X.presheaf.stalk t)]
    (hj : j ≫ projectiveStructure ℂ n = p) (P : Frames z)
    (h : Logarithm.Trivial (P.line p)) : Pic.cls z = 0 := by
  obtain ⟨l,⟨s⟩⟩ := stalk_coords hj η
  haveI := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨M⟩ := multipliers P s
  obtain ⟨d,D,C,hD,hC,hd,hc,H⟩ := M.homogeneous_formula hj m h
  let c : X.functionFieldˣ := Units.mk0 (s.ev C / (s.ev D * M.u))
    (div_ne_zero hc (mul_ne_zero hd M.nonzero))
  let r (i : X) := P.base i * c
  have E (i b : X) : r i / r b = Pic.Frame.ratio (P.gen i) (P.gen b) := by
    unfold r
    rw [← P.base_div,div_eq_iff_eq_mul,← mul_assoc,div_mul_cancel]
  have he (i : M.I) : s.ev C = s.ev (D * M.F i) * (r i).val := by
    change s.ev C = _ * ((P.base i).val * (s.ev C / (s.ev D * M.u)))
    rw [map_mul,← mul_assoc,mul_assoc (s.ev D),M.eq i,mul_div_cancel₀ _ (mul_ne_zero hd M.nonzero)]
  apply (Pic.cls_zero z).mpr
  refine trivial_of_equations (X := X) (Y := X) (Category.comp_id (genericMorphism X))
    P.frame P.mem r (fun i b => (E i b).symm) ?_
  intro i x _ hx
  change r i ∈ Regular (X := X) x
  apply regular_detect (X := X)
  intro q hq
  let t := primePoint hq
  have hi : t ∈ (P.frame i).domain :=
    (prime_spec hq).mem_open (P.frame i).test.hom.isOpenMap.isOpen_range hx
  obtain ⟨b,hb⟩ := M.covers t
  obtain ⟨f,hf,hn,hv⟩ := H b
  have h₀ : s.ev (D * M.F b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hd (M.ev_nonzero b)
  have h₁ : r b ∈ Regular t :=
    prime_unit m s (hD.mul (M.homogeneous b)) hC h₀ (he b)
      (P.frame b).test.hom.isOpenMap.isOpen_range hb (prime_codim hq)
      (fun x hx => (hf x hx).cont) hn hv
  have hr := regular_ratio (P.gen i) (P.gen b) hi hb
  rw [← E] at hr
  simpa only [div_mul_cancel] using (Regular t).mul_mem hr h₁

end
end ConjectureE.BrauerGeometry.Picard
