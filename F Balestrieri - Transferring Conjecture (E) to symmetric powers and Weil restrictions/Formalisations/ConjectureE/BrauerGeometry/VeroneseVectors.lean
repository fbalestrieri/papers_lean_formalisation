import ConjectureE.BrauerGeometry.VeroneseFamily

/-! # Unimodular vectors as projective morphisms on affine schemes -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct

namespace ConjectureE.Gabber.Param.Veronese
open ProjectiveSpace Infinitesimal SheafLift SheafLift.RootTrace
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {m d n : ℕ} {X Y Z : Scheme.{0}}
    {R S T A : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A]

open MvPolynomial

variable {v : Fin (m+1) → R}

def Unimodular (v : Fin (m+1) → R) : Prop :=
  ∀ x : PrimeSpectrum R, ∃ i, v i ∉ x.asIdeal

def basicCover (hv : Unimodular v) : (space R).OpenCover where
  I₀ := Fin (m+1)
  X i := space (Localization.Away (v i))
  f i := spec (algebraMap R (Localization.Away (v i)))
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_,fun i => ?_⟩
    · intro x
      obtain ⟨i,hi⟩ := hv x
      refine ⟨i,?_⟩
      change x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (v i))))
      rw [PrimeSpectrum.localization_away_comap_range _ (v i)]
      exact hi
    · exact inferInstanceAs (IsOpenImmersion
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (v i))))))

theorem compose_shows {c : k →+* R} {φ : R →+* S} {ψ : R →+* T}
    {q : space S ⟶ P k m} (h : Shows (φ.comp c) (φ ∘ v) q)
    (u : space T ⟶ space S) (hu : u ≫ spec φ = spec ψ) :
    Shows (ψ.comp c) (ψ ∘ v) (u ≫ q) := by
  have he : (Spec.preimage u).hom.comp φ = ψ := by
    apply spec_inj
    rw [← spec_comp,show spec (Spec.preimage u).hom = u from Spec.map_preimage _,hu]
  rw [← he]
  exact h.pull u

/-- A tuple of regular functions with no common zero defines a
projective morphism. Its coordinates on local rings are the given
functions, even when no coordinate is globally a unit. -/
theorem Unimodular.point (hv : Unimodular v) (c : k →+* R) :
    ∃ q : space R ⟶ P k m, ∀ (T : Type) [CommRing T] [IsLocalRing T] (ψ : R →+* T),
      Shows (ψ.comp c) (ψ ∘ v) (spec ψ ≫ q) := by
  let C := basicCover hv
  let f (i : Fin (m+1)) := algebraMap R (Localization.Away (v i))
  have g (i : Fin (m+1)) : ∃ q : C.X i ⟶ P k m, Shows ((f i).comp c) (f i ∘ v) q :=
    shows_exists _ i (IsLocalization.Away.algebraMap_isUnit (v i))
  choose q hq using g
  have eq (i j : C.I₀) :
      pullback.fst (C.f i) (C.f j) ≫ q i = pullback.snd (C.f i) (C.f j) ≫ q j := by
    apply local_ext
    intro T _ _ t
    let a := t ≫ pullback.fst (C.f i) (C.f j)
    let b := t ≫ pullback.snd (C.f i) (C.f j)
    let ψ := (Spec.preimage (a ≫ C.f i)).hom
    have ea : a ≫ C.f i = spec ψ := (Spec.map_preimage _).symm
    have eb : b ≫ C.f j = spec ψ := by
      rw [← ea]
      exact (Category.assoc ..).trans ((congrArg (t ≫ ·) pullback.condition.symm).trans
        (Category.assoc ..).symm)
    rw [← Category.assoc,← Category.assoc]
    exact (compose_shows (hq i) a ea).unique (compose_shows (hq j) b eb)
  let Q := C.glueMorphisms q eq
  have E i : C.f i ≫ Q = q i := C.ι_glueMorphisms q eq i
  refine ⟨Q,fun T _ _ ψ => ?_⟩
  obtain ⟨i,u,hu⟩ := local_lift (spec ψ) C
  have h := compose_shows (hq i) u hu
  rw [← E i,← Category.assoc,hu] at h
  exact h

end
end ConjectureE.Gabber.Param.Veronese
