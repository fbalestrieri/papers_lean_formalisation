import ConjectureE.Disc.BranchCenter
import ConjectureE.Branches.BranchSpecialization

/-! # Recovering an effective zero-cycle by specialization of its separated arcs -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped PowerSeries
namespace ConjectureE.Disc
open ZeroCycle
open ConjectureEGeometry.ZeroCycles (imagePoint)
open ConjectureEGeometry.ZeroCycles.Localization (fieldPoint)
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] seriesScalars finite free genericAlgebra genericSeriesScalars genericFieldScalars
  genericFinite genericPushout

variable {F C A : Type} [Field F] [CommRing C] [Algebra F⟦X⟧ C] [Module.Finite F⟦X⟧ C]
    [CommRing A] [Algebra F A] [Algebra C A] [Module.Finite F A]
    [Algebra F⟦X⟧ F] [Algebra F⟦X⟧ A] [IsScalarTower F⟦X⟧ F A] [IsScalarTower F⟦X⟧ C A]
    [Algebra.IsPushout F⟦X⟧ F C A]
    {X : Scheme.{0}} {p : X ⟶ Spec (.of F)} [LocallyOfFiniteType p] [IsSeparated p]
    {z : ZeroCycle X} (S : Separation p z)
    (g : Spec (.of C) ⟶ space p) [Mono g] [IsSeparated g]
    (d : ∀ i : Index z, Branch g (S.arc i))

theorem count_pos (hz : z ∈ effective X) (x : ClosedPoint X) (hx : x ∈ z.support) :
    0 < count z x := by
  have hn := coeff_nonneg hz x
  have hp := (FreeAbelianGroup.mem_support_iff _ _).mp hx
  unfold count
  omega

include d in
theorem recover (red : algebraMap F⟦X⟧ F = PowerSeries.constantCoeff)
    (hz : z ∈ effective X) (hdeg : degree p z = (Module.finrank F A : ℤ))
    (v : Spec (.of A) ⟶ X) (hv : v ≫ p = toBase F A)
    (he : v = base C A ≫ g ≫ pullback.fst p (base F F⟦X⟧)) :
    ofFiniteScheme p v hv = z := by
  have sq : IsPullback (base C A) (base F A) (base F⟦X⟧ C) (origin F) := by
    rw [origin, ← red]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_iff_isPushout.mpr
        (inferInstance : Algebra.IsPushout F⟦X⟧ F C A))).flip
  have surj : Function.Surjective (algebraMap F⟦X⟧ F) :=
    fun r => ⟨PowerSeries.C r,by rw [red,PowerSeries.constantCoeff_C]⟩
  apply recover_of_bounds p hz _ _ hdeg
  intro x hx
  let L := Residue p x
  let r (i : Fin (count z x)) : Index z := ⟨⟨x,hx⟩,i⟩
  let f (i : Fin (count z x)) : C →ₐ[F⟦X⟧] L⟦X⟧ := (d (r i)).φ
  let i₀ : Fin (count z x) := ⟨0,count_pos hz x hx⟩
  let e := d (r i₀)
  let q : PrimeSpectrum A := e.center sq (IsLocalRing.closedPoint L)
  refine ⟨q,?_,?_⟩
  · have eq : e.center sq ≫ v = embed p x := by rw [he]; exact e.center_eval sq
    change (e.center sq ≫ v) (IsLocalRing.closedPoint L) = x.val
    rw [eq]
    exact Scheme.fromSpecResidueField_apply _ _
  · have above (c : C) (hc : algebraMap C A c ∉ q.asIdeal) (i : Fin (count z x)) :
        IsUnit (f i c) := by
      apply (d (r i)).center_unit sq
      rw [(d (r i)).center_eq sq e]
      exact hc
    have sep : Branches.Separated f := by
      intro i j hij
      exact (d (r i)).separate (d (r j)) (fun h => hij
        (eq_of_heq (Sigma.mk.inj (S.inj h)).2))
    have h := Branches.collision_bound F f q surj above sep (fun i => (d (r i)).onto)
    rw [Fintype.card_fin,rank] at h
    exact h

end
end ConjectureE.Disc
