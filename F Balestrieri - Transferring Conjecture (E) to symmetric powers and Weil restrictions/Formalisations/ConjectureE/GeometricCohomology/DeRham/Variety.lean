import ConjectureE.GeometricCohomology.DeRham.Holomorphic
import ConjectureE.GeometricCohomology.Restriction.AffineOpen
import ConjectureE.GeometricCohomology.DeRham.SmoothMap

/-! # The oriented smooth atlas of a smooth complex variety -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open CategoryTheory.Limits Module

open Lefschetz.Analytic DeRham
open scoped ContDiff
variable {X Y : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField} {m n : ℕ}

abbrev SmoothAtlas (p : X ⟶ Spec CField) (n : ℕ) :=
  DeRham.Atlas (Fin n → ℂ) (points p)

def CompatibleAtlas (a : SmoothAtlas p n) : Prop :=
  ∀ x, ChartOn (a.chart x)

theorem CompatibleAtlas.holomorphic {a : SmoothAtlas p n} (ha : CompatibleAtlas a) :
    a.Holomorphic :=
  fun x y z hz hy => ((ha x).transition (ha y) z hz hy).differentiableAt

theorem smooth_coord [SmoothOfRelativeDimension n p] (x : Pt p) :
    ∃ B : OpenPartialHomeomorph (Fin n → ℂ) (Pt p), ChartOn B ∧ x ∈ B.target := by
  obtain ⟨A,i,f,ho,hx,hf,h⟩ := SmoothDimension.standard_chart (n := n) p (support x)
  letI : Algebra ℂ A := f.toAlgebra
  obtain ⟨g,hg,hg'⟩ := h.exists_etale_mvPolynomial
  let ψ : Polys n →ₐ[ℂ] A := ⟨g,DFunLike.congr_fun hg⟩
  have he : (MvPolynomial.aeval (R := ℂ) (ψ ∘ MvPolynomial.X)).toRingHom.Etale := by
    rw [← MvPolynomial.aeval_unique ψ]
    exact hg'
  obtain ⟨B,hb,hm,_⟩ := character_chart (A := A) i hf x hx _ he
  exact ⟨B,hb,hm⟩

theorem smooth_atlas (p : X ⟶ Spec CField) (n : ℕ) [SmoothOfRelativeDimension n p] :
    ∃ a : SmoothAtlas p n, CompatibleAtlas a := by
  choose B hb hm using smooth_coord (n := n) (p := p)
  exact ⟨⟨B,hm,fun x y z hz hy =>
    ((hb x).transition (hb y) z hz hy).contDiffAt.restrict_scalars ℝ⟩,hb⟩

variable {a : SmoothAtlas p n} {b : SmoothAtlas q m}
    (i : Y ⟶ X) (hi : i ≫ p = q)

def analyticMap : points q ⟶ points p :=
  TopCat.ofHom ⟨overMap i hi,overMap_continuous i hi⟩

theorem analytic_transition (ha : CompatibleAtlas a) (hb : CompatibleAtlas b)
    (x : Pt q) (y : Pt p) (z : Fin m → ℂ) (hz : z ∈ (b.chart x).source)
    (hy : overMap i hi (b.chart x z) ∈ (a.chart y).target) :
    AnalyticAt ℂ (mapInChart b a (analyticMap i hi) x y) z :=
  (ha y _ ((a.chart y).map_target hy)).inverse
    (g := overMap i hi ∘ b.chart x) ((hb x z hz).regular.post i) ((a.chart y).right_inv hy).symm

theorem smooth_map (ha : CompatibleAtlas a) (hb : CompatibleAtlas b) :
    SmoothMap b a (analyticMap i hi) :=
  fun x y z hz hy => (analytic_transition i hi ha hb x y z hz hy).contDiffAt.restrict_scalars ℝ

end Jet.Analytification

end
end ConjectureE.GeometricCohomology
