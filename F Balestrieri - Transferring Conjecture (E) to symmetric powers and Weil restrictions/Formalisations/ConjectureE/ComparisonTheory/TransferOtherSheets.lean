import ConjectureE.ComparisonTheory.TransferStable
import ConjectureE.ComparisonTheory.TransferRefine

/-! # Refining a splitting cover to annihilate all other summands -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace Transfer

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement Godement.System ConjectureE.ComparisonTheory
open Lefschetz.Analytic

open ConjectureE.EtaleScheme Node Node.Cohomology

variable {K : Type} [CommRing K] {W : Scheme.{0}} {u : T ⟶ Spec CField}

theorem kill_through (w : W ⟶ Y) {s : Singular (points q) K k}
    (hs : restrict (analyticMap w (p := q) rfl) K k s = 0)
    (b : T ⟶ Y) (hb : b ≫ q = u) (l : T ⟶ W) (he : b = l ≫ w) :
    restrict (analyticMap b hb) K k s = 0 := by
  have hl : l ≫ w ≫ q = u := by rw [← Category.assoc,← he,hb]
  have h : analyticMap b hb = analyticMap l hl ≫ analyticMap w (p := q) rfl := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext ((congrArg (morphism x ≫ ·) he).trans (Category.assoc ..).symm)
  rw [h,restrict_comp,hs,map_zero]

theorem kill_over (b : T ⟶ Y) (hb : b ≫ q = u) (s : Singular (points q) K k)
    (hs : restrict (analyticMap b hb) K k s = 0) :
    restrict (analyticMap b (p := q) rfl) K k s = 0 := by
  subst u
  exact hs

variable (f : Y ⟶ X) [IsFinite f] (j : S ⟶ X) [Etale (pullback.snd f j)]
    (p : X ⟶ Spec CField) (D : EtaleScheme.Cover S)

theorem refine_kill [IsAffine X] [AlgebraicGeometry.IsIntegral X]
    [IsOpenImmersion j] [Nonempty S] [Smooth p] [ContractibleSpace (Pt p)]
    [Smooth (f ≫ p)] [PreconnectedSpace D.X]
    (h : (restricted f j).Splits D.p) (z : Pt (D.p ≫ j ≫ p)) (a : Sheets f j D)
    (w : W ⟶ Y) [Etale w] (s : Singular (points (f ≫ p)) K k) (hk : 0 < k)
    (hs : restrict (analyticMap w (p := f ≫ p) rfl) K k s = 0)
    (hw : ∀ i, i ≠ a → branches f j D i (support z) ∈ Set.range w) :
    ∃ (T : Scheme.{0}) (v : T ⟶ Y) (_ : Etale v) (_ : IsAffine T),
      branches f j D a (support z) ∈ Set.range v ∧
        restrict (analyticMap v (p := f ≫ p) rfl) K k s = 0 := by
  classical
  haveI := sheets_finite f j p D z
  letI : Fintype (Sheets f j D) := Fintype.ofFinite _
  obtain ⟨T,r,_,_,⟨t,ht⟩,hr⟩ := refine_sheets w (support z) (branches f j D)
    (Finset.univ.erase a) (fun i hi => hw i (Finset.mem_erase.mp hi).1)
  have he := refined_over f j D r
  let g (i : Sheets f j D) := r ≫ branches f j D i
  have H := sum_zero f j p (r ≫ D.p) g he (refined_bijective f j p D r h) hk s
  rw [Finset.sum_eq_single a] at H
  · haveI := branches_etale f j D a
    refine ⟨T,g a,inferInstanceAs (Etale (r ≫ branches f j D a)),inferInstance,
      ⟨t,congrArg (branches f j D a) ht⟩,?_⟩
    exact kill_over (g a) (sheet_over f j p (r ≫ D.p) g he a) s H
  · intro i _ hi
    obtain ⟨l,hl⟩ := hr i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)
    exact kill_through w hs _ _ l hl
  · exact fun hn => (hn (Finset.mem_univ _)).elim

end Transfer

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
