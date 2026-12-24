import ConjectureE.ComparisonTheory.CurvePhase

/-! # Splitting via a root on one projective patch -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision Lefschetz
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

open AlgebraicGeometry CategoryTheory.Limits ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification Lefschetz.Analytic

variable {X Y S T U V W : Scheme.{0}} {p : X ⟶ Spec CField}
    {q : Y ⟶ Spec CField} {m n : ℕ}

open Cartan CategoryTheory.Limits ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
    {hj : j ≫ projectiveStructure ℂ n = p}
    {L : Line (arcs p) (Pt p)} {e : ℕ} [NeZero e]

theorem power_const {A : Type} [TopologicalSpace A] {f : A → ℂ}
    {x : A} (h : ContinuousAt f x) (hf : ∀ᶠ y in 𝓝 x, f y ^ e = 1) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  have he := (Complex.isPrimitiveRoot_exp e (NeZero.ne e)).isUnit_unit (NeZero.ne e)
  have hc : IsClosed (Set.range (phase he) \ {f x}) :=
    ((Set.finite_range (phase he)).subset (Set.diff_subset (t := {f x}))).isClosed
  have hx : f x ∈ (Set.range (phase he) \ {f x})ᶜ := fun h => h.2 rfl
  filter_upwards [hf,h.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hx)] with y hy h'
  by_contra hn
  exact h' ⟨phase_onto he _ hy,hn⟩

theorem split_of_root {A : TopCat.{0}} (f : A ⟶ points p) (E : Equation hj L e)
    (l : Fin (n+1)) (h : ∀ y, f y ∈ patch hj l)
    (hP : ∀ y, value hj l E.P (f y) ≠ 0) (t : A → ℂ) (ht : Continuous t)
    (hne : ∀ y, t y ≠ 0)
    (he : ∀ y, value hj l E.P (f y) * t y ^ e = value hj l E.Q (f y)) :
    SplitAlong L e f := by
  let s (i : Pt p) (y : A) := E.s.val (i,l) (f y) / t y
  have hs (i : Pt p) (y : A) (hy : f y ∈ L.U i) : s i y ^ e = 1 := by
    unfold s
    rw [div_pow,show E.s.val (i,l) (f y) ^ e = t y ^ e from
      mul_left_cancel₀ (hP y) ((E.eq _ _ _ hy (h _)).trans (he y).symm),div_self (pow_ne_zero _ (hne _))]
  refine ⟨s,hs,?_,?_⟩
  · intro i y hy
    refine power_const (e := e) ?_ ?_
    · exact ((E.s.2.1 (i,l) _ ⟨hy,h _⟩).cont.comp f.hom.continuous.continuousAt).div
        ht.continuousAt (hne _)
    exact (((L.opened i).preimage f.hom.continuous).eventually_mem hy).mono fun _ hz => hs _ _ hz
  intro i j y hi hj'
  unfold s
  rw [E.s.2.2.2 (i,l) (j,l) _ ⟨hi,h _⟩ ⟨hj',h _⟩]
  change L.g i j (f y) * ratio hj l l (f y) ^ E.k * _ / _ = _
  rw [ratio_self,one_pow,mul_one,mul_div_assoc]

end
end ConjectureE.ComparisonTheory.Curve
