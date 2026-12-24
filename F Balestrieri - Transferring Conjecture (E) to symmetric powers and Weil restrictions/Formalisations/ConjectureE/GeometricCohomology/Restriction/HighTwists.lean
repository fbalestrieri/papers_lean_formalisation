import ConjectureE.GeometricCohomology.Restriction.TransverseCut
import ConjectureE.GeometricCohomology.Restriction.SmoothHyperplane

/-! # High twists on smooth complex projective varieties -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

open Cartan CategoryTheory.Limits ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
  {i : Y ⟶ X} {F : MvPolynomial (Fin (n+1)) ℂ} {ι : Type}

local notation "Idx" => Fin (n+1)
variable {hj : j ≫ projectiveStructure ℂ n = p} {l t : Fin (n+1)}

theorem discrete_zero (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 0 p] :
    DiscreteTopology (Pt p) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨e,_,h⟩ := smooth_chart (m := 0) x
  have he : e.target = {x} := Set.ext fun y => by
    constructor
    · intro hy
      rw [Set.mem_singleton_iff,← e.right_inv hy,Subsingleton.elim (e.symm y) (e.symm x),
        e.right_inv h]
    rintro rfl
    exact h
  exact he ▸ e.open_target

theorem grow (m : ℕ) [SmoothOfRelativeDimension m p] [IsClosedImmersion j]
    [IsProper p] [Nonempty X] {L : Twist (arcs p) ι} {b : ι → Idx} (h : Frames hj L b) :
    L.Growing := by
  haveI : CompactSpace (Pt p) := compact j hj
  haveI : T2Space (Pt p) := hausdorff j hj
  induction m generalizing X ι with
  | zero =>
    haveI := SmoothOfRelativeDimension.smooth 0 p
    haveI := discrete_zero p
    obtain ⟨x,hx,_⟩ := Jet.point_in p isOpen_univ.isLocallyClosed Set.univ_nonempty
    haveI : Nonempty (Pt p) := ⟨⟨x,hx⟩⟩
    exact Twist.grow_discrete (modelled p 0) L
  | succ m ih =>
    obtain ⟨F,Y,i,hi,H,hF,hs,hn⟩ := hyperplane (m := m) hj
    have hi' : (i ≫ j) ≫ projectiveStructure ℂ n = i ≫ p := by rw [Category.assoc,hj]
    haveI : CompactSpace (Pt (i ≫ p)) := compact _ hi'
    haveI : T2Space (Pt (i ≫ p)) := hausdorff _ hi'
    exact (transverse (m := m) H hF h).grow (modelled _ (m+1)) (modelled _ m)
      (fun R => ih ((h.refine R).pull i) inferInstance inferInstance)

variable (hj)

def projectiveCover (L : Line (arcs p) ι) : Refinement L.U (ι × Idx) where
  V i := L.U i.1 ∩ patch hj i.2
  opened _ := (L.opened _).inter (patch_open _ _)
  covered x := by
    obtain ⟨i,hi⟩ := L.covered x
    obtain ⟨a,ha⟩ := patch_cover hj x
    exact ⟨(i,a),hi,ha⟩
  u := Prod.fst
  inside _ := Set.inter_subset_left

def projectiveTwist (L : Line (arcs p) ι) : Twist (arcs p) (ι × Idx) where
  toLine := L.refineTo (projectiveCover hj L)
  h i b := ratio hj i.2 b.2
  twist_hol i b := (ratio_hol hj i.2 b.2).mono fun _ hx => hx.1.2
  twist_self i x _ := ratio_self _ i.2 x
  twist_cocycle _ _ _ _ hi hb _ := (ratio_scale hi.2 hb.2 _).symm

theorem high_sections (m : ℕ) [SmoothOfRelativeDimension m p]
    [IsClosedImmersion j] [IsProper p] [Nonempty X] (L : Line (arcs p) ι) :
    ∀ᶠ k : ℕ in atTop, ∃ (s : ((projectiveTwist hj L).level k).sections)
      (i : ι) (a : Idx) (x : Pt p), x ∈ L.U i ∧ x ∈ patch hj a ∧ s.val (i,a) x ≠ 0 := by
  have H : Frames hj (projectiveTwist hj L) Prod.snd :=
    ⟨fun _ _ h => h.2,fun _ _ _ _ _ => rfl⟩
  filter_upwards [(grow m H).nonzero] with k hk
  obtain ⟨s,⟨i,a⟩,x,⟨hi,ha⟩,hs⟩ := hk
  exact ⟨s,i,a,x,hi,ha,hs⟩
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
