import ConjectureE.LocalPoints.ProjectiveLocalPoints
import ConjectureE.ProjectiveSpace.WeilProjectivity
import ConjectureE.Weil.WeilGeometry
import ConjectureE.Adelic.AdelicPadding

/-! # Local solubility outside a finite set of places of a number field -/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry ProjectiveWeil AuxiliaryProduct
namespace ConjectureE.Adelic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra Weil.rationalScalars
open FinitePlaces

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} (q : X ⟶ Spec (.of K))

/-- Finitely many bad rational places exclude just finitely many places of K. -/
theorem finite_above (K : Type) [Field K] [NumberField K] (S : Set (Place ℚ)) (h : S.Finite) :
    ∃ B : Set (Place K), B.Finite ∧ ∀ w ∉ B, ∃ u : FinitePlace K,
      w = .finite u ∧ Place.finite (below ℚ u) ∉ S := by
  let T (v : FinitePlace ℚ) : Set (Place K) := Set.range fun u : Above K v => Place.finite u.val
  have ht (v) : (T v).Finite := Set.finite_range _
  have hs : (Place.finite ⁻¹' S).Finite :=
    h.preimage (show Function.Injective (Place.finite (K := ℚ)) from fun _ _ => Place.finite.inj).injOn
  refine ⟨_,(hs.biUnion (t := T) (fun v _ => ht v)).union
    (Set.finite_range (ArchPlaces.atInfinity (K := K))),?_⟩
  intro w hw
  cases w with
  | finite u =>
    refine ⟨u,rfl,fun hu => hw (.inl ?_)⟩
    exact Set.mem_biUnion (show below ℚ u ∈ Place.finite ⁻¹' S from hu) ⟨Weil.aboveOwn u,rfl⟩
  | real v h => exact (hw (.inr ⟨.inl ⟨v,h⟩,rfl⟩)).elim
  | complex v h => exact (hw (.inr ⟨.inr ⟨v,h⟩,rfl⟩)).elim

/-- Apply the local points theorem over ℚ to the Weil restriction and
evaluate at each factor of the completed tensor product. -/
theorem local_points_outside (h : Variety q) :
    ∃ B : Set (Place K), B.Finite ∧ ∀ v ∉ B, v.isFin ∧
      ∃ x : Spec (.of v.FieldAt) ⟶ localScheme q v, x ≫ Adelic.over q v = 𝟙 _ := by
  obtain ⟨_,j,hj,_⟩ := h.projective
  haveI := h.proper q
  let b := Module.finBasis ℚ K
  let r := structureMap b q (i := j)
  haveI := h.smooth
  haveI := h.geometricallyIntegral
  obtain ⟨sm,ig⟩ := Weil.geometry b q j
  have hr : Variety r := ⟨sm, ProjectiveSpace.projective_weil b q j, ig⟩
  obtain ⟨S,hS,hs⟩ := LocalPoints.almost_everywhere r hr
  obtain ⟨B,hB,hb⟩ := finite_above K S hS
  refine ⟨B,hB,?_⟩
  intro w hw
  obtain ⟨u,rfl,hu⟩ := hb w hw
  obtain ⟨s⟩ := hs _ hu
  let v := below ℚ u
  letI : Algebra ℚ (FinitePlaces.Completion v) := Place.algebraAt (.finite v)
  letI : Algebra (FinitePlaces.Completion v) (FinitePlaces.Completion u) :=
    overAlgebra (below_over u)
  let t := Weil.atPoint r q (ProjectiveWeil.evaluation b q (i := j)) (evaluation_over b q)
    (F := FinitePlaces.Completion v) (FinitePlaces.Completion u) s
  exact ⟨trivial,t.val,t.property⟩

/-- Combine local points and degree injectivity outside the union of
their finite exceptional sets. -/
theorem good_of_degree [IsProper q] (h : Variety q) {n : ℕ} (d : DegreeOutside q n) :
    GoodOutside q n := by
  obtain ⟨B,hB,hb⟩ := local_points_outside q h
  obtain ⟨S,hS,hs⟩ := d
  refine ⟨B ∪ S,hB.union hS,?_⟩
  intro w hw
  obtain ⟨fin,inj⟩ := hs w (fun e => hw (.inr e))
  exact ⟨fin,(hb w (fun e => hw (.inl e))).2,inj⟩

end
end ConjectureE.Adelic
