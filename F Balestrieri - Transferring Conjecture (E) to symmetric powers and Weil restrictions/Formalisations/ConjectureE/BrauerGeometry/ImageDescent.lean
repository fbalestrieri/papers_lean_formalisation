import ConjectureE.BrauerGeometry.ImageReduced
import ConjectureE.BrauerGeometry.ImageSmooth
import ConjectureE.ComparisonTheory.EnlargeProjective

/-! # Descent of a relative projective embedding -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct

namespace ConjectureE.BrauerGeometry.Image
open ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K : Type} [Field k] [Field K]
    {U V W X Y Z : Scheme.{0}} {p : Y ⟶ Spec (.of k)}
    {q : U ⟶ Spec (.of k)} {r : V ⟶ Spec (.of k)} {m d n : ℕ}

theorem absolute_projective (hp : ProjectiveOver p)
    (j : X ⟶ overP p d) [IsClosedImmersion j] : ProjectiveOver ((j ≫ first p d) ≫ p) := by
  have hP : ProjectiveOver (projectiveStructure k d) :=
    ⟨d,𝟙 _,inferInstance,Category.id_comp _⟩
  have h := ComparisonTheory.Enlarge.projective p _ hp hP
  rw [Category.assoc]
  exact projective_finite _ h j

namespace Chart

variable {ι : Sort*} (F : ι → Chart p m d)

theorem smooth (hp : Variety p) (hc : Cover F) {j : X ⟶ overP p d}
    (h : ∀ t, (F t).Realizes j) : Smooth (j ≫ first p d) := by
  haveI := hp.proper p
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  apply smooth_by_charts
  intro y
  obtain ⟨t,ht⟩ := hc y
  obtain ⟨v,hv,_⟩ := h t
  exact ⟨_,_,_,_,_,(F t).etale,ht,hv,first_smooth _ _⟩

/-- An agreeing family of projective embeddings gives one smooth
morphism and one absolute projective embedding, with the original
projective coordinates on every chart. -/
theorem descend (hp : Variety p) (hc : Cover F) (h : ∀ s t, (F s).Agrees (F t)) :
    ∃ (X : Scheme.{0}) (j : X ⟶ overP p d), IsClosedImmersion j ∧
      Smooth (j ≫ first p d) ∧ ProjectiveOver ((j ≫ first p d) ≫ p) ∧
      ∀ t, (F t).Realizes j := by
  obtain ⟨X,j,hj,_,he⟩ := glue F hp hc h
  exact ⟨X,j,hj,smooth F hp hc he,absolute_projective hp.projective j,he⟩

end Chart

end
end ConjectureE.BrauerGeometry.Image
