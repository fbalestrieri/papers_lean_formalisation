import ConjectureE.ProjectiveSpace.LinearCharts
import ConjectureE.ProjectiveSpace.ProjectiveSimplyConnected

/-! # Projectivity under finite maps and extension of the ground field -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry SymmetricPowerCharts AuxiliaryProduct
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K : Type} [Field k] [Field K] {X Y : Scheme.{0}} {n : ℕ}
    (p : X ⟶ Spec (.of k)) (i : X ⟶ Proj (projGrading K n)) [IsAffineHom i]

def affineAtlas : Atlas p (projectiveRings i) where
  inc U := (affine_chart i U).fromSpec
  isOpen U := inferInstanceAs (IsOpenImmersion (affine_chart i U).fromSpec)
  restrict {V U} h :=
    (affine_chart i U).map_fromSpec (affine_chart i V)
      (homOfLE (show V.val ≤ U.val from h)).op
  overlap U V := by
    change Set.range (affine_chart i U).fromSpec ∩ Set.range (affine_chart i V).fromSpec ⊆
      Set.range (affine_chart i (U ⊓ V)).fromSpec
    simp only [IsAffineOpen.range_fromSpec]
    exact Set.Subset.rfl
  c U := (Spec.preimage ((affine_chart i U).fromSpec ≫ p)).hom
  «over» U := (Spec.map_preimage _).symm

def standardForm (K : Type) [Field K] {n : ℕ} (a : Fin (n+1)) :
    LinearForm (Fin (n+1)) K := ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ _⟩

abbrev standardEquations := linearEquations i (standardForm K)

theorem standard_covers : (affineAtlas p i).Covers (standardEquations i) := by
  intro x
  have hx : i x ∈ ⨆ a : Fin (n+1), Proj.basicOpen (projGrading K n) (MvPolynomial.X a) := by
    rw [standard_open_cover]
    trivial
  obtain ⟨a,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨a, ?_⟩
  change x ∈ Set.range (affine_chart i (linearChart (standardForm K a) i)).fromSpec
  rw [IsAffineOpen.range_fromSpec]
  exact ha

include i in
theorem of_affine_map [IsProper p] : ProjectiveOver p :=
  (affineAtlas p i).projective (standardEquations i) (standard_covers p i)

theorem projective_finite (hp : ProjectiveOver p) (g : Y ⟶ X) [IsFinite g] :
    ProjectiveOver (g ≫ p) := by
  haveI := ProjectiveOver.proper p hp
  obtain ⟨d,j,hj,_⟩ := hp
  exact of_affine_map (g ≫ p) (g ≫ j)

theorem projective_extension (hp : ProjectiveOver p) (f : Spec (.of K) ⟶ Spec (.of k)) :
    ProjectiveOver (pullback.snd p f) := by
  haveI := ProjectiveOver.proper p hp
  obtain ⟨d,j,hj,_⟩ := hp
  haveI : IsAffineHom (pullback.fst p f) :=
    MorphismProperty.pullback_fst p f (inferInstanceAs (IsAffineHom f))
  exact of_affine_map (pullback.snd p f) (pullback.fst p f ≫ j)

theorem variety_extension (hp : Variety p) (f : Spec (.of K) ⟶ Spec (.of k)) :
    Variety (pullback.snd p f) := by
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  exact ⟨inferInstance,projective_extension p hp.projective f,inferInstance⟩

end
end ConjectureE.ProjectiveSpace
