import ConjectureE.GeometricCohomology.Restriction.SchemeArcs

/-! # A smooth nonempty hyperplane section, including the curve case -/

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

variable {hj : j ≫ projectiveStructure ℂ n = p} {l t : Fin (n+1)}

theorem cut_nonempty [IsClosedImmersion j] [IsClosedImmersion i]
    [SmoothOfRelativeDimension (m+1) p] [IsProper p] [Nonempty X]
    (hj : j ≫ projectiveStructure ℂ n = p) (hF : F.IsHomogeneous 1)
    (H : Cut i j p F) : Nonempty Y := by
  by_contra he
  have ht : j ⁻¹ᵁ Proj.basicOpen (projGrading ℂ n) F = ⊤ := by
    refine top_unique fun x _ => ?_
    by_contra hx
    have hm : x ∈ Set.range i := by
      rw [H.range hj hF Nat.zero_lt_one,ConnectedSections.mem_locus]
      exact hx
    exact he ⟨hm.choose⟩
  have ha := (Proj.isAffineOpen_basicOpen (projGrading ℂ n) F hF Nat.zero_lt_one).preimage j
  rw [ht] at ha
  haveI : IsAffine (⊤ : X.Opens) := ha
  haveI : IsAffine X := IsAffine.of_isIso X.topIso.inv
  haveI : IsFinite p := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance,inferInstance⟩
  haveI : DiscreteTopology X := by
    rw [← isDiscrete_univ_iff]
    have h := p.isDiscrete_preimage_singleton (IsLocalRing.closedPoint ℂ)
    rwa [show p ⁻¹' ({IsLocalRing.closedPoint ℂ} : Set (Spec CField)) = Set.univ from
      Set.eq_univ_of_forall (fun x => Subsingleton.elim _ _)] at h
  have h := topologicalKrullDim_zero_of_discreteTopology X
  rw [SmoothDimension.field_dimension (n := m+1) p] at h
  exact Nat.not_succ_le_zero m (by exact_mod_cast h)

open MvPolynomial SmoothDimension

theorem hyperplane [IsClosedImmersion j]
    [hp : SmoothOfRelativeDimension (m+1) p] [IsProper p] [Nonempty X]
    (hj : j ≫ projectiveStructure ℂ n = p) :
    ∃ (F : MvPolynomial (Fin (n+1)) ℂ) (Y : Scheme.{0}) (u : Y ⟶ X),
      IsClosedImmersion u ∧ Cut u j p F ∧ F.IsHomogeneous 1 ∧
        SmoothOfRelativeDimension m (u ≫ p) ∧ Nonempty Y := by
  let B := pureSystem (m := m) hj Nat.zero_lt_one
  haveI : IsAffineHom (first B.I p) :=
    MorphismProperty.pullback_fst p (ground B.I ℂ) inferInstance
  obtain ⟨Z,v,hv,H⟩ := exists_cut (first B.I p ≫ j) (second B.I p) B.form_homogeneous
  haveI := SmoothOfRelativeDimension.smooth (m+1) p
  haveI := polynomial_dimension ℂ B.I
  haveI ht := B.total_dimension (m := m) hj H
  rw [← Category.assoc] at ht
  obtain ⟨g,hg,h⟩ := general_fibre (m := m) (d := Fintype.card B.I)
    (v ≫ second B.I p) (ground B.I ℂ)
  obtain ⟨a,ha⟩ : ∃ a, MvPolynomial.eval a g ≠ 0 := by
    by_contra! h
    exact hg (MvPolynomial.funext fun v => by rw [h,map_zero])
  have sq := IsPullback.of_hasPullback v (graph p a)
  have hc := H.change_parameters sq (MvPolynomial.eval a) (graph_second (p := p) a)
  rw [graph_first_assoc] at hc
  haveI hd := h (fun x => by
    rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
    exact mt (closed_preimage (MvPolynomial.eval a) g).mp ha)
      (sq.paste_vert (graph_square (p := p) a))
  have hf : (B.member a).IsHomogeneous 1 := B.member_homogeneous a
  exact ⟨B.member a,_,_,inferInstance,hc,hf,hd,cut_nonempty (m := m) hj hf hc⟩
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
