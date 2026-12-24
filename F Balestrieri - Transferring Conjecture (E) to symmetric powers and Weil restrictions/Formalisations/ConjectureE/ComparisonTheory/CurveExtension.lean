import ConjectureE.ComparisonTheory.CurveRamification
import ConjectureE.ComparisonTheory.CurveLocal

/-! # Extending every character after a single change of curve -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision Lefschetz
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

open AlgebraicGeometry CategoryTheory.Limits ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification Lefschetz.Analytic

variable {X Y S T U V W : Scheme.{0}} {p : X ⟶ Spec CField}
    {q : Y ⟶ Spec CField} {m n : ℕ}

theorem character_extension {A B C D : TopCat.{0}} [T1Space A] [T1Space B]
    [StronglyLocallyContractibleSpace C]
    {i : C ⟶ A} {j : D ⟶ B} {f : D ⟶ C} {g : B ⟶ A}
    (hi : IsOpenEmbedding i) (hj : IsEmbedding j) (hfi : (Set.range i)ᶜ.Finite)
    (hfj : (Set.range j)ᶜ.Finite) (he : ∀ t, g (j t) = i (f t)) (hn : 0 < n)
    (h : ∀ x ∉ Set.range i, Powered (i ∘ f) n x)
    (a : Singular C (ZMod n) 1) :
    ∃ b : Singular B (ZMod n) 1, restrict j (ZMod n) 1 b = restrict f (ZMod n) 1 a := by
  apply extend_finite j hj hfj
  intro y _
  by_cases hy : g y ∈ Set.range i
  · exact ordinary hi he hy a
  obtain ⟨D,h₁,h₂,t,ht,hpow⟩ := h (g y) hy
  exact ramified hi.isEmbedding hfi he hy h₁ h₂ hn t ht hpow a

theorem projective_t1 (p : X ⟶ Spec CField) (hp : ProjectiveOver p) : T1Space (Pt p) := by
  obtain ⟨d,j,hj,h⟩ := hp
  haveI := Analytic.hausdorff j h
  exact inferInstanceAs (T1Space (points p))

theorem extends_on_model (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 1 p]
    [AlgebraicGeometry.IsIntegral X] (hp : ProjectiveOver p)
    (i : Y ⟶ X) [IsOpenImmersion i] [Nonempty Y]
    (f : T ⟶ Y) [Nonempty T] (j : T ⟶ S) [IsOpenImmersion j]
    (g : S ⟶ X) [AlgebraicGeometry.IsIntegral S] [SmoothOfRelativeDimension 1 (g ≫ p)]
    (hg : ProjectiveOver (g ≫ p)) (he : j ≫ g = f ≫ i) (hn : 0 < n)
    (h : ∀ x ∉ Set.range (mapOver p i), Powered (mapOver p (f ≫ i)) n x)
    (a : Singular (points (i ≫ p)) (ZMod n) 1) :
    ∃ b : Singular (points (g ≫ p)) (ZMod n) 1,
      restrict (analyticMap j (show j ≫ g ≫ p = j ≫ g ≫ p from rfl)) (ZMod n) 1 b =
        restrict (analyticMap f (show f ≫ i ≫ p = j ≫ g ≫ p from by
          rw [← Category.assoc,← he,Category.assoc])) (ZMod n) 1 a := by
  haveI := hp.proper p
  haveI := hg.proper _
  haveI := projective_t1 p hp
  haveI := projective_t1 _ hg
  haveI : SmoothOfRelativeDimension 1 (i ≫ p) := smoothOfRelativeDimension_comp 0 1 i p
  haveI := Connected.smooth_contractible (i ≫ p) 1
  have hc : f ≫ i ≫ p = j ≫ g ≫ p := by rw [← Category.assoc,← he,Category.assoc]
  refine character_extension (i := analyticMap i (show i ≫ p = i ≫ p from rfl))
    (g := analyticMap g (show g ≫ p = g ≫ p from rfl)) (open_embedding_over i rfl)
    (open_embedding_over j rfl).isEmbedding (finite_holes p i rfl)
    (finite_holes (g ≫ p) j rfl) ?_ hn ?_ a
  · intro t
    apply Subtype.ext
    change (morphism t ≫ j) ≫ g = (morphism t ≫ f) ≫ i
    rw [Category.assoc,he,Category.assoc]
  intro x hx
  have he' : j ≫ g ≫ p = (f ≫ i) ≫ p := by rw [← Category.assoc,he]
  let k := overMap (𝟙 T) ((Category.id_comp _).trans he'.symm)
  have hk : Continuous k := overMap_continuous _ _
  have H := (h x hx).precomp hk
  have H' : (mapOver p (f ≫ i)) ∘ k = (mapOver p i) ∘ (overMap f hc) := by
    funext z
    apply Subtype.ext
    change (morphism z ≫ 𝟙 T) ≫ f ≫ i = (morphism z ≫ f) ≫ i
    rw [Category.comp_id,Category.assoc]
  rw [H'] at H
  exact H

end
end ConjectureE.ComparisonTheory.Curve
