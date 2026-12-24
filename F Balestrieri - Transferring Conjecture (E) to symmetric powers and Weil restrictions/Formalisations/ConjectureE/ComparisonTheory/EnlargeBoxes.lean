import ConjectureE.ProjectiveSpace.FiniteProjective

/-! # Projectivity of products via the standard affine charts -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.ComparisonTheory.Enlarge
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open ProjectiveSpace ConjectureEGeometry ConjectureEGeometry.AuxiliaryProduct SymmetricPowerCharts
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {X Y S T : Scheme.{0}} {m n d r : ℕ}

variable (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    (j : X ⟶ Proj (projGrading k m)) (b : Y ⟶ Proj (projGrading k n))

/-- The box formed by arbitrary affine open subschemes in the two factors. -/
theorem affine_rectangle {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (pullback.fst p q ⁻¹ᵁ U ⊓ pullback.snd p q ⁻¹ᵁ V) := by
  haveI : IsAffine U.toScheme := hU
  haveI : IsAffine V.toScheme := hV
  let f := pullback.map (U.ι ≫ p) (V.ι ≫ q) p q U.ι V.ι (𝟙 _) (by simp) (by simp)
  have he : f.opensRange = pullback.fst p q ⁻¹ᵁ U ⊓ pullback.snd p q ⁻¹ᵁ V := by
    apply TopologicalSpace.Opens.ext
    simp [f,Scheme.Pullback.range_map]
  rw [← he]
  exact isAffineOpen_opensRange f

abbrev Boxes := ProjectiveChart j × ProjectiveChart b

def rectangle (U : Boxes j b) : (pullback p q).Opens :=
  pullback.fst p q ⁻¹ᵁ U.1.val ⊓ pullback.snd p q ⁻¹ᵁ U.2.val

theorem rectangle_mono {U V : Boxes j b} (h : U ≤ V) :
    rectangle p q j b U ≤ rectangle p q j b V :=
  fun _ hx => ⟨(show U.1.val ≤ V.1.val from h.1) hx.1,
    (show U.2.val ≤ V.2.val from h.2) hx.2⟩

theorem rectangle_inf (U V : Boxes j b) :
    rectangle p q j b (U ⊓ V) = rectangle p q j b U ⊓ rectangle p q j b V := by
  ext x
  exact and_and_and_comm

def rings : ChartRings (Boxes j b) where
  ring U := .of Γ(pullback p q,rectangle p q j b U)
  res h := ((pullback p q).presheaf.map (homOfLE (rectangle_mono p q j b h)).op).hom
  res_id U := by
    change ((pullback p q).presheaf.map (𝟙 _)).hom = _
    simp
  res_comp a c := by
    rw [← CommRingCat.hom_comp, ← (pullback p q).presheaf.map_comp]
    rfl

variable [IsAffineHom j] [IsAffineHom b]

theorem affine (U : Boxes j b) : IsAffineOpen (rectangle p q j b U) :=
  affine_rectangle p q (affine_chart j U.1) (affine_chart b U.2)

def boxes : Atlas (pullback.fst p q ≫ p) (rings p q j b) where
  inc U := (affine p q j b U).fromSpec
  isOpen U := inferInstanceAs (IsOpenImmersion (affine p q j b U).fromSpec)
  restrict {V U} h :=
    (affine p q j b U).map_fromSpec (affine p q j b V)
      (homOfLE (rectangle_mono p q j b h)).op
  overlap U V := by
    change Set.range (affine p q j b U).fromSpec ∩ Set.range (affine p q j b V).fromSpec ⊆
      Set.range (affine p q j b (U ⊓ V)).fromSpec
    simp only [IsAffineOpen.range_fromSpec,rectangle_inf]
    exact Set.Subset.rfl
  c U := (Spec.preimage ((affine p q j b U).fromSpec ≫ pullback.fst p q ≫ p)).hom
  «over» U := (Spec.map_preimage _).symm

end
end ConjectureE.ComparisonTheory.Enlarge
