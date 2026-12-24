import ConjectureE.LocalApproximation.PlaceNorms
import ConjectureEGeometry.WeakApproximation
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

/-! # Weak approximation in the completions of an arbitrary number field

For Propositions 3.2 and 3.4, choose a single family of coefficients
satisfying open conditions at finitely many places simultaneously.
At a complex place we use the chosen embedding of the number field.
-/

open NumberField ConjectureEGeometry.Specialization
open scoped ConjectureE.LocalApproximation
namespace ConjectureE.Transfer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {F : Type} [Field F] [NumberField F]

def absolute : Place F → AbsoluteValue F ℝ
  | .finite u => u.val
  | .real u _ | .complex u _ => u.val

theorem norm_at (v : Place F) (a : F) :
    ‖algebraMap F v.FieldAt a‖ = absolute v a := by
  cases v with
  | finite u => exact FinitePlaces.norm_map u a
  | real u h => exact InfinitePlace.norm_embedding_of_isReal h a
  | complex u h => exact InfinitePlace.norm_embedding_eq u a

theorem absolute_nontrivial (v : Place F) : (absolute v).IsNontrivial := by
  cases v with
  | finite u => exact FinitePlaces.finite_nontrivial u
  | real u _ | complex u _ => exact InfinitePlace.isNontrivial u

theorem finite_infinite_inequivalent (u : FinitePlace F) (v : InfinitePlace F) :
    ¬ u.val.IsEquiv v.val := by
  intro h
  have ha := FinitePlaces.nonarchimedean (algebraMap F (FinitePlaces.Completion u)) 1 1
  change ‖algebraMap F (FinitePlaces.Completion u) (1+1)‖ ≤
    max ‖algebraMap F (FinitePlaces.Completion u) 1‖
      ‖algebraMap F (FinitePlaces.Completion u) 1‖ at ha
  rw [FinitePlaces.norm_map,FinitePlaces.norm_map,map_one,max_self] at ha
  have hb := h.le_one_iff.mp ha
  have h2 : v.val (1+1) = 2 := by
    change v (1+1) = 2
    simpa [one_add_one_eq_two] using v.map_natCast 2
  rw [h2] at hb
  norm_num at hb

theorem absolute_pairwise : Pairwise fun u v : Place F =>
    ¬ (absolute u).IsEquiv (absolute v) := by
  intro u v huv he
  cases u with
  | finite w =>
    cases v with
    | finite t => exact huv (congrArg Place.finite (FinitePlaces.unique_place he))
    | real t _ | complex t _ => exact finite_infinite_inequivalent w t he
  | real w hw =>
    cases v with
    | finite t => exact finite_infinite_inequivalent t w he.symm
    | real t ht =>
      have : w = t := InfinitePlace.eq_iff_isEquiv.mpr he
      subst t
      exact huv rfl
    | complex t ht =>
      have : w = t := InfinitePlace.eq_iff_isEquiv.mpr he
      subst t
      exact (InfinitePlace.not_isReal_iff_isComplex.mpr ht) hw
  | complex w hw =>
    cases v with
    | finite t => exact finite_infinite_inequivalent t w he.symm
    | real t ht =>
      have : w = t := InfinitePlace.eq_iff_isEquiv.mpr he
      subst t
      exact (InfinitePlace.not_isReal_iff_isComplex.mpr hw) ht
    | complex t ht =>
      have : w = t := InfinitePlace.eq_iff_isEquiv.mpr he
      subst t
      exact huv rfl

omit [Field F] [NumberField F] in
private theorem transport_dense {W L : Type} [NormedField W] [NormedField L]
    (e : W ≃+* L) (h : ∀ x, ‖e x‖ = ‖x‖) {f : F → W} (hd : DenseRange f) :
    DenseRange (fun a => e (f a)) :=
  e.surjective.denseRange.comp hd (AddMonoidHomClass.isometry_of_norm e h).continuous

open InfinitePlace.Completion in
theorem dense_at (v : Place F) : DenseRange (algebraMap F v.FieldAt) := by
  cases v with
  | finite w =>
    exact @transport_dense F (FinitePlaces.Completion w) _ _ (LocalApproximation.normedAt (.finite w))
      (RingEquiv.refl _) (fun _ => rfl) _ (w.maximalIdeal.denseRange_algebraMap F)
  | real w hw =>
    have hd : DenseRange (InfinitePlace.embedding_of_isReal hw) := by
      have h := (surjective_extensionEmbeddingOfIsReal hw).denseRange.comp
        UniformSpace.Completion.denseRange_coe (isometry_extensionEmbeddingOfIsReal hw).continuous
      exact h.mono (by
        rintro _ ⟨x,rfl⟩
        exact ⟨_,(extensionEmbeddingOfIsReal_coe hw x).symm⟩)
    exact @transport_dense F ℝ _ _ (LocalApproximation.normedAt (.real w hw))
      (RingEquiv.refl _) (fun _ => rfl) _ hd
  | complex w hw =>
    have hd : DenseRange w.embedding := by
      have h := (surjective_extensionEmbedding_of_isComplex hw).denseRange.comp
        UniformSpace.Completion.denseRange_coe (isometry_extensionEmbedding w).continuous
      exact h.mono (by
        rintro _ ⟨x,rfl⟩
        exact ⟨_,(extensionEmbedding_coe w x).symm⟩)
    exact @transport_dense F ℂ _ _ (LocalApproximation.normedAt (.complex w hw))
      (RingEquiv.refl _) (fun _ => rfl) _ hd

def mapAt (v : Place F) : WithAbs (absolute v) →+* v.FieldAt :=
  (algebraMap F v.FieldAt).comp (WithAbs.equiv _).toRingHom

theorem dense_diagonal (S : Set (Place F)) (hS : S.Finite) :
    DenseRange (fun a : F => fun v : S => algebraMap F v.val.FieldAt a) := by
  haveI := hS.to_subtype
  have hd := denseDiagonalWithAbs (fun v : S => absolute v.val)
    (fun v => absolute_nontrivial v.val)
    (fun _ _ h => absolute_pairwise (fun e => h (Subtype.ext e)))
  have hi (v : Place F) : Isometry (mapAt v) :=
    AddMonoidHomClass.isometry_of_norm _ fun x => norm_at v (WithAbs.equiv _ x)
  have he (v : Place F) : DenseRange (mapAt v) :=
    (dense_at v).mono (by rintro _ ⟨a,rfl⟩; exact ⟨WithAbs.toAbs _ a,rfl⟩)
  exact (DenseRange.piMap (fun v : S => he v.val)).comp hd
    (Continuous.piMap fun v => (hi v.val).continuous)

/-- One common coefficient vector satisfies all prescribed open local
conditions. The coordinates may be coupled at each individual place. -/
theorem approximate_coefficients {ι : Type} (S : Set (Place F)) (hS : S.Finite)
    (U : ∀ v : S, Set (ι → v.val.FieldAt))
    (op : ∀ v, IsOpen (U v)) (ne : ∀ v, (U v).Nonempty) :
    ∃ a : ι → F, ∀ v : S, (fun i => algebraMap F v.val.FieldAt (a i)) ∈ U v := by
  haveI := hS.to_subtype
  let box : Set (ι → ∀ v : S, v.val.FieldAt) := ⋂ v : S, {x | (fun i => x i v) ∈ U v}
  have opened : IsOpen box := by
    refine isOpen_iInter_of_finite fun v => (op v).preimage ?_
    exact continuous_pi fun i => (continuous_apply v).comp (continuous_apply i)
  choose x hx using ne
  have nonempty : box.Nonempty := ⟨fun i v => x v i,Set.mem_iInter.mpr hx⟩
  obtain ⟨a,ha⟩ := (DenseRange.piMap (fun _ : ι => dense_diagonal S hS)).exists_mem_open
    opened nonempty
  exact ⟨a,Set.mem_iInter.mp ha⟩

end
end ConjectureE.Transfer
