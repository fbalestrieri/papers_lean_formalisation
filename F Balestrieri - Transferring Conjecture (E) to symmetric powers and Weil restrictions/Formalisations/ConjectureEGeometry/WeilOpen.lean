import ConjectureEGeometry.WeilEvaluation
import ConjectureEGeometry.ProjectiveAtlas

/-! # Open charts for Weil restriction

The parameters whose entire finite fibre maps into a prescribed open form an
open set. For a projective target over an infinite field, a single affine
chart can contain the image of any such fibre. These opens therefore cover the
parameter scheme.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.WeilEvaluation
open ZeroCycles SymmetricPowerCharts
noncomputable section
universe u

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] [Module.Finite k K]
  {R V : Scheme.{u}} (p : R ⟶ Spec (.of k)) (ε : scalarExtension K p ⟶ V) (U : V.Opens)

/-- Parameters all of whose geometric fibre maps into U. -/
def chartLocus : R.Opens :=
  ⟨(extensionProjection K p '' ((ε ⁻¹' (U:Set V))ᶜ))ᶜ,
   ((extensionProjection K p).isClosedMap _ (U.isOpen.preimage ε.continuous).isClosed_compl).isOpen_compl⟩

theorem mem_chartLocus (r : R) : r ∈ chartLocus K p ε U ↔
    ∀ x : scalarExtension K p, extensionProjection K p x = r → ε x ∈ U := by
  classical
  change (¬ ∃ x, ε x ∉ U ∧ extensionProjection K p x = r) ↔ _
  constructor
  · intro h x eq
    by_contra hn
    exact h ⟨x, hn, eq⟩
  · rintro h ⟨x, hn, eq⟩
    exact hn (h x eq)

attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type u} (j : V ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [Infinite K]

/-- Every parameter is covered by one affine projective chart containing the
entire finite fibre of that parameter, including all nonsplit residue points. -/
theorem chartLocus_cover : (⨆ U : ProjectiveChart j, chartLocus K p ε U.val) = ⊤ := by
  apply top_le_iff.mp
  intro r _
  let f := extensionProjection K p
  let J := f ⁻¹' ({r} : Set R)
  haveI : Finite J := (f.finite_preimage_singleton r).to_subtype
  obtain ⟨U, hU⟩ := exists_chart_for_support (i := j) ε (fun x : J => x.val)
  apply TopologicalSpace.Opens.mem_iSup.mpr
  exact ⟨U, (mem_chartLocus K p ε U.val r).mpr (fun x hx => hU ⟨x,hx⟩)⟩

end
end ConjectureEGeometry.WeilEvaluation
