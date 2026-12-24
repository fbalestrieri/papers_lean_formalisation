import ConjectureE.LocalApproximation.PlaceNorms
import ConjectureEGeometry.WeakApproximation
import ConjectureE.ArchPlaces.ArchTensor

/-! # Weak approximation in the specified completions of ℚ -/

open NumberField Topology
open ConjectureEGeometry.Specialization
namespace ConjectureE.LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

/-- The non-normalized absolute values induced by the chosen completions. -/
def rationalAbs (v : Place ℚ) : AbsoluteValue ℚ ℝ := place (Rat.castHom v.FieldAt)

theorem rationalAbs_finite (u : FinitePlace ℚ) : rationalAbs (.finite u) = u.val := by
  letI : Algebra ℚ (FinitePlaces.Completion u) := Place.algebraAt (.finite u)
  ext a
  change ‖Rat.castHom (FinitePlaces.Completion u) a‖ = _
  rw [RingHom.ext_rat (Rat.castHom _) (algebraMap ℚ (FinitePlaces.Completion u))]
  exact FinitePlaces.norm_map u a

theorem rationalAbs_real (u : InfinitePlace ℚ) (hu : u.IsReal) :
    rationalAbs (.real u hu) 2 = 2 := by
  change ‖Rat.castHom ℝ 2‖ = _
  norm_num

theorem rationalAbs_nontrivial (v : Place ℚ) : (rationalAbs v).IsNontrivial := by
  cases v with
  | finite u => rw [rationalAbs_finite]; exact FinitePlaces.finite_nontrivial u
  | real u hu => exact ⟨2,by norm_num,by rw [rationalAbs_real]; norm_num⟩
  | complex u hu =>
    exact False.elim ((InfinitePlace.not_isReal_iff_isComplex.mpr hu) (ArchPlaces.rational_real u))

theorem finite_real (u : FinitePlace ℚ) (w : InfinitePlace ℚ) (h : w.IsReal) :
    ¬ (rationalAbs (.finite u)).IsEquiv (rationalAbs (.real w h)) := by
  intro he
  have H := FinitePlaces.nonarchimedean (Rat.castHom (FinitePlaces.Completion u)) 1 1
  change rationalAbs (.finite u) (1+1) ≤ max (rationalAbs (.finite u) 1) (rationalAbs (.finite u) 1) at H
  rw [map_one,max_self,one_add_one_eq_two] at H
  have eq := he.le_one_iff.mp H
  rw [rationalAbs_real] at eq
  norm_num at eq

theorem rationalAbs_pairwise : Pairwise fun v w => ¬ (rationalAbs v).IsEquiv (rationalAbs w) := by
  intro v w h he
  cases v with
  | finite u =>
    cases w with
    | finite a =>
      rw [rationalAbs_finite,rationalAbs_finite] at he
      exact h (congrArg Place.finite (FinitePlaces.unique_place he))
    | real a ha => exact finite_real u a ha he
    | complex a ha => exact (InfinitePlace.not_isReal_iff_isComplex.mpr ha) (ArchPlaces.rational_real a)
  | real u hu =>
    cases w with
    | finite a => exact finite_real a u hu (AbsoluteValue.IsEquiv.symm he)
    | real a ha => cases Subsingleton.elim u a; exact h rfl
    | complex a ha => exact (InfinitePlace.not_isReal_iff_isComplex.mpr ha) (ArchPlaces.rational_real a)
  | complex u hu => exact (InfinitePlace.not_isReal_iff_isComplex.mpr hu) (ArchPlaces.rational_real u)

theorem complete_dense_transport {F E : Type} [NormedField F] [CharZero F] [CompleteSpace F]
    [NormedField E] [CharZero E] (e : F ≃+* E)
    (norm : ∀ a, ‖e a‖ = ‖a‖) (h : DenseRange (Rat.cast : ℚ → F)) :
    CompleteSpace E ∧ DenseRange (Rat.cast : ℚ → E) := by
  have hi : Isometry e := isometry_iff_dist_eq.mpr (fun x y => by
    rw [dist_eq_norm,dist_eq_norm,← map_sub,norm])
  let i : F ≃ᵢ E := ⟨e,hi⟩
  refine ⟨i.completeSpace_iff.mp inferInstance, ?_⟩
  have hd := e.surjective.denseRange.comp h hi.continuous
  simpa only [Function.comp_def,map_ratCast] using hd

theorem complete_dense (v : Place ℚ) :
    CompleteSpace v.FieldAt ∧ DenseRange (Rat.cast : ℚ → v.FieldAt) := by
  cases v with
  | finite u =>
    letI : Algebra ℚ (FinitePlaces.Completion u) := Place.algebraAt (.finite u)
    have hd := u.maximalIdeal.denseRange_algebraMap ℚ
    rw [RingHom.ext_rat (algebraMap ℚ (FinitePlaces.Completion u)) (Rat.castHom _)] at hd
    exact @complete_dense_transport (FinitePlaces.Completion u) _ _ _ _
      (normedAt (.finite u)) _ (RingEquiv.refl _) (fun _ => rfl) hd
  | real a ha =>
    exact @complete_dense_transport ℝ _ _ _ _ (normedAt (.real a ha)) _
      (RingEquiv.refl _) (fun _ => rfl) Rat.denseRange_cast
  | complex u hu =>
    exact False.elim ((InfinitePlace.not_isReal_iff_isComplex.mpr hu) (ArchPlaces.rational_real u))

def toPlace (v : Place ℚ) : WithAbs (rationalAbs v) →+* v.FieldAt :=
  (Rat.castHom v.FieldAt).comp (WithAbs.equiv _).toRingHom

theorem toPlace_isometry (v : Place ℚ) : Isometry (toPlace v) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  rfl

theorem toPlace_dense (v : Place ℚ) : DenseRange (toPlace v) :=
  (complete_dense v).2.mono (by
    rintro _ ⟨a,rfl⟩
    exact ⟨WithAbs.toAbs _ a,rfl⟩)

/-- The approximation theorem includes both the adic completions and
the real place in the same product. -/
theorem dense_rationals (S : Set (Place ℚ)) (hS : S.Finite) :
    DenseRange (fun a : ℚ => fun v : S => (a : v.val.FieldAt)) := by
  haveI := hS.to_subtype
  have dense := denseDiagonalWithAbs (fun v : S => rationalAbs v.val)
    (fun v => rationalAbs_nontrivial v.val)
    (fun _ _ h => rationalAbs_pairwise (fun e => h (Subtype.ext e)))
  exact (DenseRange.piMap (fun v : S => toPlace_dense v.val)).comp dense
    (Continuous.piMap fun v => (toPlace_isometry v.val).continuous)

/-- Simultaneous approximation in an affine parameter space. -/
theorem approximate {ι : Type*} (S : Set (Place ℚ)) (hS : S.Finite)
    (U : ∀ v : S, Set (ι → v.val.FieldAt))
    (op : ∀ v, IsOpen (U v)) (ne : ∀ v, (U v).Nonempty) :
    ∃ a : ι → ℚ, ∀ v : S, (fun i => (a i : v.val.FieldAt)) ∈ U v := by
  haveI := hS.to_subtype
  let box : Set (ι → ∀ v : S, v.val.FieldAt) := ⋂ v : S, {x | (fun i => x i v) ∈ U v}
  have opened : IsOpen box := by
    refine isOpen_iInter_of_finite fun v => (op v).preimage ?_
    exact continuous_pi fun i => (continuous_apply v).comp (continuous_apply i)
  choose x hx using ne
  have nonempty : box.Nonempty := ⟨fun i v => x v i,Set.mem_iInter.mpr hx⟩
  obtain ⟨a,ha⟩ := (DenseRange.piMap (fun _ : ι => dense_rationals S hS)).exists_mem_open
    opened nonempty
  exact ⟨a,Set.mem_iInter.mp ha⟩

end
end ConjectureE.LocalApproximation
