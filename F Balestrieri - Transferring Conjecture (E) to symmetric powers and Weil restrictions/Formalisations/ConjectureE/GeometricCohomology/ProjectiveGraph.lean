import ConjectureE.GeometricCohomology.ImageChart
import ConjectureE.GeometricCohomology.GenericGraph

/-! # The closed projective graph with its ratio chart equations -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "G" => projGrading k n
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {i : D ⟶ X} {Q : Fin (r+1) → MvPolynomial (Fin (n+1)) k}

/-- Closed graph in the projective parameter product, characterized
by its full scheme structure on every standard affine chart. -/
structure ProjectiveGraph (j : X ⟶ Proj G) (p : X ⟶ Spec (.of k))
    (Q : Fin (r+1) → Poly k) where
  Z : Scheme.{0}
  u : Z ⟶ parameterProduct p r
  [closed : IsClosedImmersion u]
  chart : ∀ l (B : RatioChart j p Q l), ∃ w, IsPullback w B.u u (chartIn p l)

attribute [instance] ProjectiveGraph.closed

theorem graph_exists [IsIntegral X] [Infinite k] [IsClosedImmersion i] [Nonempty D]
    [IsAffineHom j] [SmoothOfRelativeDimension (m+r+1) p]
    [SmoothOfRelativeDimension m (i ≫ p)]
    (hj : j ≫ projectiveStructure k n = p) (hi : ZeroScheme i j p Q)
    (hQ : ∀ l, (Q l).IsHomogeneous d) (hd : 0 < d) :
    Nonempty (ProjectiveGraph j p Q) := by
  let η := X.fromSpecResidueField (genericPoint X)
  haveI : IsDominant η := by
    constructor
    intro x
    apply closure_mono _ (specializes_iff_mem_closure.mp
      (show genericPoint X ⤳ x from (genericPoint_spec X).specializes trivial))
    exact Set.singleton_subset_iff.mpr ⟨IsLocalRing.closedPoint (X.residueField (genericPoint X)),Scheme.fromSpecResidueField_apply _ _⟩
  obtain ⟨a,_,ha⟩ := generic_graph (m := m) hj hi hQ hd η
  refine ⟨⟨a.ker.subscheme,a.ker.subschemeι,?_⟩⟩
  intro l B
  obtain ⟨b,hb,he⟩ := ha l B
  exact chart_of_image he

namespace ProjectiveGraph

variable (A : ProjectiveGraph j p Q)

abbrev β := A.u ≫ baseMap p r
abbrev f := A.u ≫ parameterMap p r

instance proper [IsProper p] : IsProper A.f := by
  unfold f parameterMap
  infer_instance

theorem over_ground : A.β ≫ p = A.f ≫ projectiveStructure k r := by
  rw [β,f,Category.assoc,Category.assoc,pullback.condition]

theorem parameter_chart (l : Fin (r+1)) (B : RatioChart j p Q l) :
    ∃ w : B.Z ⟶ A.Z, IsOpenImmersion w ∧ w ≫ A.β = ambient B.u ∧
      IsPullback w (projection B.u) A.f (parameterChart k l) := by
  obtain ⟨w,sq⟩ := A.chart l B
  exact ⟨w,MorphismProperty.of_isPullback sq.flip (inferInstanceAs (IsOpenImmersion (chartIn p l))),
    by rw [β,← Category.assoc,sq.w,Category.assoc,chartIn_base],
    sq.paste_vert (chartIn_square p l)⟩

theorem chart_cover [IsAffineHom j] (hQ : ∀ l, (Q l).IsHomogeneous d)
    (z : A.Z) :
    ∃ (l : Fin (r+1)) (B : RatioChart j p Q l) (w : B.Z ⟶ A.Z),
      IsOpenImmersion w ∧ z ∈ Set.range w ∧ w ≫ A.β = ambient B.u ∧
      IsPullback w (projection B.u) A.f (parameterChart k l) := by
  obtain ⟨l,x,hx⟩ := parameter_cover k (A.f z)
  obtain ⟨B⟩ := RatioChart.exists_chart (j := j) p hQ l
  obtain ⟨w,hw,hb,sq⟩ := A.parameter_chart l B
  obtain ⟨t,ht,_⟩ := Scheme.exists_preimage_of_isPullback sq z x hx.symm
  exact ⟨l,B,w,hw,⟨t,ht⟩,hb,sq⟩

end ProjectiveGraph

end
end ConjectureE.GeometricCohomology
