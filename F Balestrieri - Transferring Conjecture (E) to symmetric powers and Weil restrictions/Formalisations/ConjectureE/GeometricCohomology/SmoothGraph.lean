import ConjectureE.GeometricCohomology.ProjectiveGraph

/-! # Smoothness in the projective parameter space -/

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
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

local notation "Rng" => MvPolynomial (Fin r) k

variable {i : D ⟶ X} {Q : Fin (r+1) → MvPolynomial (Fin (n+1)) k}
local notation "Base" => Proj (projGrading k r)

namespace ProjectiveGraph
variable (A : ProjectiveGraph j p Q)

theorem descend_dimension {l : Fin (r+1)} {B : RatioChart j p Q l} {w : B.Z ⟶ A.Z}
    [IsOpenImmersion w] (sq : IsPullback w (projection B.u) A.f (parameterChart k l))
    {z : B.Z} (h : DimAt m (projection B.u) z) :
    DimAt m A.f (w z) := by
  apply DimAt.descend_open
  rw [sq.w]
  obtain ⟨V,a,ha,hr,hd⟩ := h
  exact ⟨V,a,ha,hr,by rw [← Category.assoc]; exact smoothOfRelativeDimension_comp m 0 _ _⟩

variable [IsClosedImmersion i] [IsAffineHom j]
    [hp : SmoothOfRelativeDimension (m+r+1) p]
    [hs : SmoothOfRelativeDimension m (i ≫ p)]

theorem smooth_total (hj : j ≫ projectiveStructure k n = p) (hi : ZeroScheme i j p Q)
    (hQ : ∀ l, (Q l).IsHomogeneous d) (hd : 0 < d) :
    SmoothOfRelativeDimension (m+1+r) (A.f ≫ projectiveStructure k r) := by
  rw [dimAt_iff]
  intro z
  obtain ⟨l,B,w,hw,hr,hb,sq⟩ := A.chart_cover hQ z
  refine ⟨_,w,hw,hr,?_⟩
  rw [← Category.assoc,sq.w,Category.assoc,parameterChart_over]
  exact B.equations.smooth_total (m := m) hj (hi.reorder l)
    (hQ l) (fun a => hQ (l.succAbove a)) hd

/-- Parameters over which the family is smooth at the whole fibre
and of the indicated relative dimension. -/
def smoothBase (a : ℕ) : Set Base :=
  (A.f '' {x | DimAt a A.f x}ᶜ)ᶜ

omit [IsAffineHom j] in
theorem smoothBase_open [IsProper p] (a : ℕ) : IsOpen (A.smoothBase a) :=
  (A.f.isClosedMap _ (dimAt_open A.f).isClosed_compl).isOpen_compl

omit [IsAffineHom j] in
theorem mem_smoothBase {a : ℕ} {t : Base} : t ∈ A.smoothBase a ↔
    ∀ z, A.f z = t → DimAt a A.f z := by
  constructor
  · intro h z e
    by_contra hn
    exact h ⟨z,hn,e⟩
  · rintro h ⟨z,hn,e⟩
    exact hn (h z e)

omit [IsAffineHom j] in
theorem smoothBase_pull {a : ℕ} {v : T ⟶ Base} {b : Y ⟶ A.Z} {q : Y ⟶ T}
    (sq : IsPullback b q A.f v) (hv : ∀ t, v t ∈ A.smoothBase a) :
    SmoothOfRelativeDimension a q := by
  rw [dimAt_iff]
  intro y
  exact DimAt.pull sq ((A.mem_smoothBase.mp (hv (q y))) (b y) (congrArg (fun m => m y) sq.w))

theorem smoothBase_nonempty [CharZero k] [IsProper p]
    (hj : j ≫ projectiveStructure k n = p) (hi : ZeroScheme i j p Q)
    (hQ : ∀ l, (Q l).IsHomogeneous d) (hd : 0 < d) :
    (A.smoothBase (m+1)).Nonempty := by
  obtain ⟨B⟩ := RatioChart.exists_chart (j := j) p hQ 0
  obtain ⟨w,hw,_,sq⟩ := A.parameter_chart 0 B
  let t := genericPoint ↥(Spec (.of Rng))
  refine ⟨parameterChart k 0 t,A.mem_smoothBase.mpr ?_⟩
  intro z hz
  obtain ⟨x,hx,he⟩ := Scheme.exists_preimage_of_isPullback sq z t hz
  haveI := B.equations.smooth_total (m := m) hj (hi.reorder 0) (hQ 0)
    (fun a => hQ ((0 : Fin (r+1)).succAbove a)) hd
  haveI := parameter_dimension k r
  haveI := SmoothOfRelativeDimension.smooth r (ground (Fin r) k)
  haveI := SmoothOfRelativeDimension.smooth (m+1+r) (projection B.u ≫ ground (Fin r) k)
  rw [← hx]
  exact A.descend_dimension sq (dimAt_comp (m := m+1) (d := r) _ (ground (Fin r) k) x
    (GenericSmoothness.smooth_along_generic _ (ground (Fin r) k) x he))

end ProjectiveGraph

end
end ConjectureE.GeometricCohomology
