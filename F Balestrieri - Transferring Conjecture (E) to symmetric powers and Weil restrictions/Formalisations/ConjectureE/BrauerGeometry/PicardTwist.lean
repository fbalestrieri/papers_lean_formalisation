import ConjectureE.BrauerGeometry.PicardDenominators

/-! # Twisting a holomorphic trivialisation into a projective section -/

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
local notation "Idx" => Fin (n+1)
local notation "Poly" => MvPolynomial Idx ℂ
variable {l a : Fin (n+1)}

variable {P : Frames z} {s : Coords j (genericPoint X) l}
namespace Multipliers
variable (M : Multipliers P s)

variable [IsClosedImmersion j]

theorem section_exists (hj : j ≫ projectiveStructure ℂ n = p) (f : X → Pt p → ℂ)
    (hf : ∀ i, Hol (arcs p) (f i) ((P.line p).U i))
    (he : ∀ i b x, x ∈ (P.line p).U i → x ∈ (P.line p).U b →
      f i x = (P.line p).g i b x * f b x) :
    ∃ t : LocalSections hj M.d,
      ∀ (i : M.I) a x, x ∈ (P.line p).U i → x ∈ patch hj a →
        t.val a x = value hj a (M.F i) x * f i x := by
  choose b hb using M.covers
  let g (a : Idx) (x : Pt p) := value hj a (M.F (b (support x))) x * f (b (support x)) x
  have E (i : M.I) (a : Idx) (x : Pt p) (hi : x ∈ (P.line p).U i) (hx : x ∈ patch hj a) :
      g a x = value hj a (M.F i) x * f i x := by
    have hu : x ∈ (P.line p).U (b (support x)) := hb _
    unfold g
    rw [he _ _ x hu hi,← mul_assoc]
    exact congrArg (· * f i x) (M.value_trans _ i hu hi hx)
  have H (a : Idx) : Hol (arcs p) (g a) (patch hj a) := by
    intro x hx
    let i := b (support x)
    have hi : x ∈ (P.line p).U i := hb _
    apply ((value_hol hj a (M.F i) x hx).mul (hf i x hi)).congr
    filter_upwards [((P.line p).opened i).mem_nhds hi,(patch_open hj a).mem_nhds hx]
      with y h h' using (E i a y h h').symm
  have G (a c : Idx) (x : Pt p) (ha : x ∈ patch hj a) (hc : x ∈ patch hj c) :
      g a x = (twisting hj M.d).g a c x * g c x := by
    unfold g
    rw [value_scale ha hc (M.homogeneous _),mul_assoc]
    rfl
  refine ⟨(twisting hj M.d).makeSection g H G,?_⟩
  intro i a x hi hx
  exact ((twisting hj M.d).makeSection_apply hx).trans (E i a x hi hx)

/-- Clearing denominators on the finite cover and applying the algebraicity
of a holomorphic section of a high twist gives a single generic formula.
The equation is valid even at zeros of the denominator. -/
theorem homogeneous_formula (hj : j ≫ projectiveStructure ℂ n = p) (m : ℕ)
    [SmoothOfRelativeDimension m p] [IsProper p] [PreconnectedSpace (Pt p)]
    (h : Logarithm.Trivial (P.line p)) :
    ∃ (d : ℕ) (D C : Poly), D.IsHomogeneous d ∧ C.IsHomogeneous (d + M.d) ∧
      s.ev D ≠ 0 ∧ s.ev C ≠ 0 ∧
      ∀ i : M.I, ∃ f : Pt p → ℂ, Hol (arcs p) f ((P.line p).U i) ∧
        (∀ x ∈ (P.line p).U i, f x ≠ 0) ∧
        ∀ a x, x ∈ (P.line p).U i → x ∈ patch hj a →
          value hj a (D * M.F i) x * f x = value hj a C x := by
  obtain ⟨f,hf,hn,he⟩ := h
  obtain ⟨t,ht⟩ := M.section_exists hj f hf he
  obtain ⟨d,D,C,hD,hC,h₁,h₂⟩ := algebraic hj m t
  have hd := generic_nonzero (hj := hj) s hD h₁
  have e (i : M.I) a x (hi : x ∈ (P.line p).U i) (hx : x ∈ patch hj a) :
      value hj a (D * M.F i) x * f i x = value hj a C x := by
    have hu : value hj a (D * M.F i) x = value hj a D x * value hj a (M.F i) x := map_mul _ _ _
    rw [hu,mul_assoc,← ht _ _ _ hi hx,h₂ _ _ hx]
  refine ⟨d,D,C,hD,hC,hd,?_,fun i => ⟨f i,hf i,hn i,e i⟩⟩
  obtain ⟨a,x,hx,_⟩ := h₁
  obtain ⟨i,hi⟩ := M.covers (support x)
  have hv := hD.mul (M.homogeneous i)
  have hh : s.ev (D * M.F i) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hd (M.ev_nonzero _)
  obtain ⟨y,hy,h'y,h''y⟩ := ((fresh_value m hv (nonzero_generic hj s hv hh) hx).and_eventually
    (((patch_open hj a).eventually_mem hx).and (((P.line p).opened _).eventually_mem hi))).exists
  apply generic_nonzero (hj := hj) s hC
  exact ⟨a,y,h'y,by rw [← e i _ _ h''y h'y]; exact mul_ne_zero hy (hn _ _ h''y)⟩
end Multipliers

end
end ConjectureE.BrauerGeometry.Picard
