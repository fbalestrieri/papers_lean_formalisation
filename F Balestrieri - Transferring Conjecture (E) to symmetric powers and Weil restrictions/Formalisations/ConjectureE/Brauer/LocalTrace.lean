import ConjectureE.Brauer.ThickPoint

/-! # The trace on a finite local algebra in characteristic zero

A coefficient field is obtained by lifting the residue field across
the nilpotent maximal ideal. The trace to this coefficient field counts
multiplicity. The trace from it to the base field is corestriction.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Brauer
open ZeroCycle
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable (k R : Type u) [Field k] [CommRing R] [Algebra k R] [Module.Finite k R]

attribute [local instance] ZeroCycle.finite_over_base

omit [Module.Finite k R] in
theorem flat_over_field : Flat (toBase k R) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat k R))

attribute [local instance] flat_over_field

theorem trace_congr {X Y : Scheme.{u}} (p q : X ⟶ Y)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    [IsFinite q] [Flat q] [LocallyOfFinitePresentation q] (e : p = q) :
    finiteFlatBrauerTrace p = finiteFlatBrauerTrace q := by subst q; rfl

variable [CharZero k] [IsLocalRing R]

theorem coefficientField :
    ∃ σ : ResidueField R →ₐ[k] R, ∀ x, residue R (σ x) = x := by
  haveI : IsArtinianRing R := IsArtinianRing.of_finite k R
  let L := ResidueField R
  haveI : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
  obtain ⟨σ,hσ⟩ := Algebra.FormallySmooth.exists_lift (maximalIdeal R)
    ((isArtinianRing_iff_isNilpotent_maximalIdeal R).mp inferInstance)
    (AlgHom.id k L : L →ₐ[k] R ⧸ maximalIdeal R)
  exact ⟨σ, fun x => DFunLike.congr_fun hσ x⟩

theorem surjective_residue [IsArtinianRing R] :
    Surjective (Spec.map (CommRingCat.ofHom (residue R))) := by
  constructor
  intro x
  let y := (Classical.arbitrary (PrimeSpectrum (ResidueField R)))
  refine ⟨y, ?_⟩
  suffices ∀ a b : PrimeSpectrum R, a = b from this _ _
  intro a b
  apply PrimeSpectrum.ext
  exact (eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime a.asIdeal)).trans
    (eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime b.asIdeal)).symm

theorem trace_local (a : Br (Spec (.of R))) :
    finiteFlatBrauerTrace (toBase k R) a =
      (Module.length R R).toNat •
        finiteFlatBrauerTrace (toBase k (ResidueField R))
          (brauerPullback (Spec.map (CommRingCat.ofHom (residue R))) a) := by
  let L := ResidueField R
  obtain ⟨σ,hσ⟩ := coefficientField k R
  letI : Algebra L R := σ.toRingHom.toAlgebra
  haveI : IsScalarTower k L R := IsScalarTower.of_algebraMap_eq fun t => (σ.commutes t).symm
  haveI : Module.Finite L R := Module.Finite.of_restrictScalars_finite k L R
  haveI : IsArtinianRing R := IsArtinianRing.of_finite k R
  have hr : Module.finrank L R = (Module.length R R).toNat := by
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := k) (M := L))
    rw [Module.finrank_mul_finrank, local_finrank k R, Nat.mul_comm]
  let p := toBase L R
  let q := toBase k L
  let j := Spec.map (CommRingCat.ofHom (residue R))
  haveI : Surjective j := surjective_residue R
  have e : toBase k R = p ≫ q := by
    dsimp only [p, q, toBase]
    rw [IsScalarTower.algebraMap_eq k L R, CommRingCat.ofHom_comp, Spec.map_comp]
  have s : j ≫ p = 𝟙 _ := by
    dsimp only [j,p,toBase]
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact hσ x
  have rank (x : PrimeSpectrum L) : p.finrank x = (Module.length R R).toNat := by
    rw [← hr]
    exact (Scheme.Hom.finrank_SpecMap_algebraMap L R x).trans
      (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := L) (M := R)) x)
  rw [trace_congr _ _ e, brauerTrace_comp p q (finiteFree_field p),
    trace_thickPoint p j s _ rank, map_nsmul]

end
end ConjectureE.Brauer
