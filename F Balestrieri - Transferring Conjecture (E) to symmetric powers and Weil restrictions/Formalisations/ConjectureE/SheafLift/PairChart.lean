import ConjectureE.SheafLift.HyperplaneClass

/-! # A principal affine presentation of two intersecting standard charts -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Projective
open ProjectiveSpace ConjectureEGeometry.AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

open Divisor
variable (k : Type) [Field k] {i : Fin (d+1)} (j : Other i)

abbrev localRing := Localization.Away (MvPolynomial.X (R := k) j)

abbrev pairMap : space (localRing k j) ⟶ P k d :=
  Pic.basicMap (MvPolynomial.X j) ≫ polynomialChart i k

instance pair_open : IsOpenImmersion (pairMap k j) := by
  unfold pairMap
  infer_instance

theorem poly_range (i : Fin (d+1)) :
    Set.range (polynomialChart i k) = Set.range (chartMap k i) := by
  rw [polynomialChart_eq]
  change Set.range (chartMap k i ∘ spec (dehomogenize i k)) = _
  rw [Set.range_comp,(spec (dehomogenize i k)).surjective.range_eq,Set.image_univ]

theorem chart_range (i : Fin (d+1)) : Set.range (chartMap k i) =
    (Proj.basicOpen (projGrading k d) (MvPolynomial.X i) : Set (P k d)) := by
  change ((chartMap k i).opensRange : Set (P k d)) = _
  simp only [chartMap,Proj.opensRange_awayι]

theorem pair_range :
    Set.range (pairMap k j) = Set.range (chartMap k i) ∩ Set.range (chartMap k j.val) := by
  have H (t : space (MvPolynomial (Other i) k)) :
      polynomialChart i k t ∈ Set.range (chartMap k j.val) ↔
        t ∈ Set.range (Pic.basicMap (MvPolynomial.X j)) := by
    rw [chart_range]
    change t ∈ polynomialChart i k ⁻¹ᵁ Proj.basicOpen (projGrading k d) (MvPolynomial.X j.val) ↔ _
    rw [polynomialChart,affinePoint_preimage,insertOne_other,PrimeSpectrum.mem_basicOpen]
    exact (Pic.basic_mem _ _).symm
  rw [← poly_range]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨⟨_,rfl⟩,(H _).mpr ⟨z,rfl⟩⟩
  rintro ⟨⟨t,rfl⟩,ht⟩
  obtain ⟨z,rfl⟩ := (H t).mp ht
  exact ⟨z,rfl⟩

abbrev pairTest : (P k d).Etale :=
  MorphismProperty.Over.mk ⊤ (pairMap k j) (inferInstance : Etale (pairMap k j))

abbrev pairLeft : pairTest k j ⟶ chart k d i :=
  MorphismProperty.Over.homMk
    (Pic.basicMap (MvPolynomial.X j) ≫ spec (dehomogenize i k))
    ((Category.assoc ..).trans (congrArg (_ ≫ ·) (polynomialChart_eq i k).symm))

theorem test_map {U V : (P k d).Etale} [IsOpenImmersion V.hom]
    (h : Set.range U.hom ⊆ Set.range V.hom) : Nonempty (U ⟶ V) :=
  ⟨MorphismProperty.Over.homMk (IsOpenImmersion.lift V.hom U.hom h)
    (IsOpenImmersion.lift_fac ..)⟩

def pairRight : pairTest k j ⟶ chart k d j.val :=
  Classical.choice (test_map k (by
    change Set.range (pairMap k j) ⊆ Set.range (chartMap k j.val)
    rw [pair_range]
    exact Set.inter_subset_right))

theorem to_pair {V : (P k d).Etale} (a : V ⟶ chart k d i)
    (b : V ⟶ chart k d j.val) : Nonempty (V ⟶ pairTest k j) := by
  haveI : IsOpenImmersion (pairTest k j).hom := pair_open k j
  apply test_map
  change Set.range V.hom ⊆ Set.range (pairMap k j)
  rw [pair_range]
  exact Set.subset_inter (Pic.through_of_lift (MorphismProperty.Over.w a))
    (Pic.through_of_lift (MorphismProperty.Over.w b))

end
end ConjectureE.SheafLift.Projective
