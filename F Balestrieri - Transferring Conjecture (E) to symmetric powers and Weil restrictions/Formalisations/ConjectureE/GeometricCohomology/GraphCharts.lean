import ConjectureE.GeometricCohomology.ProjectiveEquations

/-! # The graph chart containing the inverse image of a nonvanishing locus -/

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

namespace ProjectiveGraph
variable (A : ProjectiveGraph j p Q)

theorem parameterChart_range (k : Type) [Field k] (l : Fin (r+1)) :
    Set.range (parameterChart k l) =
      (Proj.basicOpen (projGrading k r) (MvPolynomial.X l) : Set (Proj (projGrading k r))) := by
  let c := reindexChart k l ≫ Infinitesimal.spec (dehomogenize l k)
  have he : parameterChart k l = c ≫ chartMap k l := by
    rw [parameterChart_eq,polynomialChart_eq,show c = _ from rfl,Category.assoc]
  rw [he]
  change Set.range (chartMap k l ∘ c) = _
  rw [Set.range_comp,c.surjective.range_eq,Set.image_univ]
  change ((chartMap k l).opensRange : Set (Proj (projGrading k r))) = _
  simp only [chartMap,Proj.opensRange_awayι]

/-- Every point over the open where one section is nonzero lies in
the corresponding affine parameter chart. -/
theorem chart_of_nonzero [IsAffineHom j] (hj : j ≫ projectiveStructure k n = p)
    (hQ : ∀ l, (Q l).IsHomogeneous d) (hd : 0 < d)
    {l : Fin (r+1)} {z : A.Z} (hz : A.β z ∉ locus j (Q l)) :
    A.f z ∈ Set.range (parameterChart k l) := by
  let x := A.Z.fromSpecResidueField z
  let E := A.Z.residueField z
  let a := IsLocalRing.closedPoint E
  obtain ⟨c,hc⟩ := sp_surjective (x ≫ A.β ≫ p)
  obtain ⟨v,s,hv,hx⟩ := exists_coordinates c (x ≫ A.β ≫ j)
    (by rw [Category.assoc,Category.assoc,hj]; exact hc.symm)
  obtain ⟨t,b,ht,hy⟩ := exists_coordinates c (x ≫ A.f)
    (by rw [Category.assoc,← A.over_ground]; exact hc.symm)
  have h := (A.test hQ (x ≫ A.u) (c := c) (v := v) (hv := hv) (t := t) (ht := ht)
    (by rw [Category.assoc,← Category.assoc A.u]; exact hx)
    (by rw [Category.assoc]; exact hy)).mp ⟨x,rfl⟩
  have he : x a = z := Scheme.fromSpecResidueField_apply _ _
  have hn : a ∈ (x ≫ A.β ≫ j) ⁻¹ᵁ Proj.basicOpen G (Q l) := by
    change j (A.β (x a)) ∈ Proj.basicOpen G (Q l)
    rw [he]
    exact not_not.mp (mt (mem_locus _ _).mpr hz)
  rw [hx,affinePoint_homogeneous c v s hv hd (hQ l),h l] at hn
  rw [parameterChart_range,← he]
  change a ∈ (x ≫ A.f) ⁻¹ᵁ Proj.basicOpen (projGrading k r) (MvPolynomial.X l)
  rw [hy,affinePoint_preimage]
  exact fun h => hn (a.asIdeal.mul_mem_right _ h)

theorem ratio_open [IsAffineHom j] (hj : j ≫ projectiveStructure k n = p)
    (hQ : ∀ l, (Q l).IsHomogeneous d) (hd : 0 < d) (l : Fin (r+1)) :
    ∃ a : (domain j (Q l) : Scheme.{0}) ⟶ A.Z,
      IsPullback a (𝟙 _) A.β (domain j (Q l)).ι := by
  let U := domain j (Q l)
  obtain ⟨B⟩ := RatioChart.exists_chart (j := j) p hQ l
  obtain ⟨w,hw,hb,sq⟩ := A.parameter_chart l B
  obtain ⟨v,hv⟩ := B.equations.graph_section hj hd (hQ l)
  refine ⟨v ≫ w,IsPullback.mk' (by rw [Category.assoc,hb,hv.w])
    (fun _ _ _ _ e => (cancel_mono (𝟙 _)).mp e) ?_⟩
  intro T x b e
  have he : Set.range x ⊆ Set.range w := by
    rintro _ ⟨t,rfl⟩
    have ht : A.β (x t) ∉ locus j (Q l) := by
      rw [← Scheme.Hom.comp_apply,e]
      exact fun h => (mem_locus _ _).mp h (b t).property
    obtain ⟨a,ha⟩ := A.chart_of_nonzero hj hQ hd ht
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback sq _ _ ha.symm
    exact ⟨z,hz⟩
  let y := IsOpenImmersion.lift w x he
  have hy : y ≫ w = x := IsOpenImmersion.lift_fac ..
  have H : y ≫ ambient B.u = b ≫ U.ι := by rw [← hb,← Category.assoc,hy,e]
  exact ⟨hv.lift _ _ H,by rw [← Category.assoc,hv.lift_fst,hy],hv.lift_snd ..⟩

end ProjectiveGraph

end
end ConjectureE.GeometricCohomology
