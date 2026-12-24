import ConjectureE.Gabber.EtaleRootSections

/-! # An affine finite free cover on which a Kummer class is Zariski locally trivial -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
open CurveMap CurveMap.Plane
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

/-- A standard étale neighbourhood of a given point that splits the class. -/
structure Chart (x : H (space R) n 2) (t : space R) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra R A]
  presentation : StandardEtalePresentation R A
  hit : t ∈ Set.range (spec (algebraMap R A))
  vanishes : rootsPullback (spec (algebraMap R A)) n 2 x = 0

attribute [instance] Chart.ring Chart.algebra

theorem chart_exists (x : H (space R) n 2) (t : space R) :
    Nonempty (Chart x t) := by
  obtain ⟨U,⟨u,hu⟩,hx⟩ := LowDegree.zero_on_test x t
  haveI := U.prop
  obtain ⟨B,j,hj,⟨y,hy⟩,-⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show u ∈ (⊤ : U.left.Opens) from trivial)
  let f := (Spec.preimage (j ≫ U.hom)).hom
  letI : Algebra R B := f.toAlgebra
  have hf : spec (algebraMap R B) = j ≫ U.hom := Spec.map_preimage _
  haveI : Algebra.Etale R B := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom (algebraMap R B))).mp
      (show Etale (spec (algebraMap R B)) by rw [hf]; infer_instance))
  obtain ⟨a,ha,h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) y.asIdeal
  let A := Localization.Away a
  let l := spec (algebraMap B A)
  have hy' : y ∈ Set.range l := by
    have H := PrimeSpectrum.localization_away_comap_range A a
    exact (eq_iff_iff.mp congr(y ∈ $H)).mpr ha
  obtain ⟨z,hz⟩ := hy'
  have he : spec (algebraMap R A) = l ≫ j ≫ U.hom := by
    rw [← hf,IsScalarTower.algebraMap_eq R B A,← spec_comp]
  refine ⟨⟨A,Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some,⟨z,?_⟩,?_⟩⟩
  · erw [he,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hz,hy,hu]
  · rw [he,rootsPullback_comp,AddMonoidHom.comp_apply,rootsPullback_comp,AddMonoidHom.comp_apply]
    exact (congrArg (fun z => rootsPullback l n 2 (rootsPullback j n 2 z)) hx).trans
      (by rw [map_zero,map_zero])

def LocallyZero (x : H Y n 2) : Prop :=
  ∀ t : Y, ∃ U : Y.Opens, t ∈ U ∧ rootsPullback U.ι n 2 x = 0

/-- Finite free Zariski trivialisation in the affine part of Gabber's theorem.
The covering algebra can have nilpotents. -/
theorem affine_cover [Nontrivial R] (x : H (space R) n 2) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B), Nontrivial B ∧
      Module.Finite R B ∧ Module.Free R B ∧
      LocallyZero (rootsPullback (spec (algebraMap R B)) n 2 x) := by
  let c := fun t => (chart_exists x t).some
  let p := fun t => (c t).presentation.f
  let j := fun t => spec (algebraMap R (c t).A)
  let V := fun t => Set.range (j t)
  have ho : ∀ t, IsOpen (V t) := by
    intro t
    haveI : Algebra.IsStandardEtale R (c t).A := ⟨⟨(c t).presentation⟩⟩
    haveI : Etale (j t) := etale_spec R _
    exact (j t).isOpenMap.isOpen_range
  have hc : Set.univ ⊆ ⋃ t, V t := fun t _ => Set.mem_iUnion.mpr ⟨t,(c t).hit⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V ho hc
  obtain ⟨B,hB,hA,hN,hF,hL,hr⟩ := finite_free_family p (fun t => (c t).presentation.P.monic_f) s
  refine ⟨B,hB,hA,hN,hF,hL,?_⟩
  intro t
  obtain ⟨u,hu,ht⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (spec (algebraMap R B) t)))
  obtain ⟨U,hU,l,he⟩ := local_section (c u).presentation (hr u hu) t ht
  refine ⟨U,hU,?_⟩
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,← he,rootsPullback_comp,
    AddMonoidHom.comp_apply,(c u).vanishes,map_zero]

end
end ConjectureE.Gabber
