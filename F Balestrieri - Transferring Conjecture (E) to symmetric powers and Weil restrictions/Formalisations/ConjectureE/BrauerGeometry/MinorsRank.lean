import ConjectureE.SpreadCover.CompletionSquare
import ConjectureE.Gabber.SemilocalBasis

/-! # Spreading a finite free chart about a point -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.BrauerGeometry.Minors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

variable {R A S B : CommRingCat.{0}} {X Y Z : Scheme.{0}} {m : ℕ}

variable {D W : Scheme.{0}} (p : Y ⟶ X) [IsFinite p]

/-- Restrict a pullback over an open subscheme to an affine chart. -/
theorem restrict_chart {a : D ⟶ Y} {b : D ⟶ W} {o : W ⟶ X}
    [IsOpenImmersion o] (sq : IsPullback a b p o)
    (U : X.Opens) (hU : IsAffineOpen U) (hu : U ≤ o.opensRange) :
    ∃ (i : Spec Γ(X,U) ⟶ W) (j : Spec Γ(Y,p ⁻¹ᵁ U) ⟶ D),
      i ≫ o = hU.fromSpec ∧ j ≫ a = (hU.preimage p).fromSpec ∧
        IsPullback j (Spec.map (p.app U)) b i := by
  let i := IsOpenImmersion.lift o hU.fromSpec (by rw [hU.range_fromSpec]; exact hu)
  have hi : i ≫ o = hU.fromSpec := IsOpenImmersion.lift_fac ..
  have H := (SpreadCover.open_chart p U hU).flip
  have he : (hU.preimage p).fromSpec ≫ p = (Spec.map (p.app U) ≫ i) ≫ o := by
    rw [H.w, Category.assoc, hi]
  let j := sq.lift _ _ he
  have hj : j ≫ a = (hU.preimage p).fromSpec := sq.lift_fst ..
  refine ⟨i,j,hi,hj,IsPullback.of_right ?_ (sq.lift_snd ..) sq⟩
  rw [hj, hi]
  exact H

theorem chart_rank {a : D ⟶ Y} {b : D ⟶ W} {o : W ⟶ X} [IsOpenImmersion o]
    (sq : IsPullback a b p o) [Flat b] (rk : ∀ x, b.finrank x = m)
    (U : X.Opens) (hU : IsAffineOpen U) (hu : U ≤ o.opensRange) :
    (p.app U).hom.Flat ∧ ∀ x, (p.app U).hom.finrank x = m := by
  obtain ⟨i,j,-,-,H⟩ := restrict_chart p sq U hU hu
  haveI : IsFinite b := MorphismProperty.of_isPullback sq inferInstance
  have hf : Flat (Spec.map (p.app U)) := MorphismProperty.of_isPullback H inferInstance
  have ht := Flat.SpecMap_iff.mp hf
  refine ⟨ht,fun x => ?_⟩
  rw [← Scheme.Hom.finrank_SpecMap_eq_finrank (p.finite_app _ hU) ht,
    Scheme.Hom.finrank_of_isPullback _ _ _ _ H]
  exact rk _

open Gabber
open scoped TensorProduct

theorem basis_away {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [Module.Finite R M] [Module.Flat R M]
    (h : ∀ y : PrimeSpectrum R, Module.rankAtStalk M y = m) (x : PrimeSpectrum R) :
    ∃ r : R, r ∉ x.asIdeal ∧
      Nonempty (Module.Basis (Fin m) (Localization.Away r) (LocalizedModule.Away r M)) := by
  haveI := Module.finitePresentation_of_finite R M
  let T := x.asIdeal.primeCompl
  let k := Localization T
  let N := LocalizedModule T M
  let u := LocalizedModule.mkLinearMap T M
  have hu := Cartesian.of_base (IsLocalizedModule.isBaseChange T k u)
  haveI : Module.Finite k N := inferInstanceAs (Module.Finite (Localization T) (LocalizedModule T M))
  haveI : Module.Flat k N := Module.Flat.of_isLocalizedModule k T u
  haveI : Finite (MaximalSpectrum k) := by
    haveI : IsLocalRing k := inferInstanceAs (IsLocalRing (Localization.AtPrime x.asIdeal))
    infer_instance
  obtain ⟨b⟩ := Selected.basis_semilocal (R := k) (M := N) (m := m)
    (fun y => (hu.rank y).trans (h _))
  obtain ⟨r, hr, b', _⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers T u k b
  exact ⟨r, hr, ⟨b'⟩⟩

end
end ConjectureE.BrauerGeometry.Minors
