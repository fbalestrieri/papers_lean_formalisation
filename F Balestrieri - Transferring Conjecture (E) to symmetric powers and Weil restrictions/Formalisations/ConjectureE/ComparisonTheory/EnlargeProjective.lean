import ConjectureE.ComparisonTheory.EnlargeRatios

/-! # A finite family of affine complementary opens on the product -/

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

local notation "I" => Fin (m+1) × Fin (n+1)
local notation "Z" => pullback p q

variable [IsAffineHom j] [IsAffineHom b]

def segre : Equations (rings p q j b) I where
  U i := box j b i
  s i u := sectionAt p q j b i u
  diag := section_diag p q j b
  cocycle i u w V hi hu := section_cocycle p q j b i u w
    (rectangle_mono p q j b hi) (rectangle_mono p q j b hu)
  loc i u V h := by
    let a := (Z).presheaf.map (homOfLE (rectangle_mono p q j b h)).op (sectionAt p q j b i u)
    have he : rectangle p q j b (V ⊓ box j b u) = (Z).basicOpen a := by
      dsimp only [a]
      rw [rectangle_inf,Scheme.basicOpen_res,section_open,← inf_assoc,
        inf_eq_left.mpr (rectangle_mono p q j b h)]
    exact (affine p q j b V).isLocalization_of_eq_basicOpen a
      (homOfLE (rectangle_mono p q j b inf_le_left)) he

include p in
theorem standard_open (x : X) : ∃ i : Fin (m+1),
    x ∈ (linearChart (standardForm k i) j).val := by
  obtain ⟨i,hi⟩ := standard_covers p j x
  change x ∈ Set.range (affine_chart j (linearChart (standardForm k i) j)).fromSpec at hi
  rw [IsAffineOpen.range_fromSpec] at hi
  exact ⟨i,hi⟩

theorem covers : (boxes p q j b).Covers (segre p q j b) := by
  intro x
  obtain ⟨i,hi⟩ := standard_open p j (pullback.fst p q x)
  obtain ⟨u,hu⟩ := standard_open q b (pullback.snd p q x)
  refine ⟨(i,u),?_⟩
  change x ∈ Set.range (affine p q j b (box j b (i,u))).fromSpec
  rw [IsAffineOpen.range_fromSpec]
  exact ⟨hi,hu⟩

theorem projective (hp : ProjectiveOver p) (hq : ProjectiveOver q) :
    ProjectiveOver (pullback.fst p q ≫ p) := by
  haveI := hp.proper p
  haveI := hq.proper q
  obtain ⟨m,j,hj,_⟩ := hp
  obtain ⟨n,b,hb,_⟩ := hq
  exact (boxes p q j b).projective (segre p q j b) (covers p q j b)

end
end ConjectureE.ComparisonTheory.Enlarge
