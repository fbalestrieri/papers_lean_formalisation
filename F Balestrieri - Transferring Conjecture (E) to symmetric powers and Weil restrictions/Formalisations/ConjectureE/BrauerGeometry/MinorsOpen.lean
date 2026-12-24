import ConjectureE.BrauerGeometry.MinorsRank
import ConjectureE.BrauerGeometry.MinorsSheaf

/-! # The ideal is trivial on the flat locus of prescribed rank -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.BrauerGeometry.Minors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

variable {R A S B : CommRingCat.{0}} {X Y Z : Scheme.{0}} {m : ℕ}

def Based (q : R ⟶ A) (m : ℕ) : Prop :=
  letI := q.hom.toAlgebra
  Nonempty (Module.Basis (Fin m) R A)

open Gabber

theorem based_away [IsNoetherianRing R] (q : R ⟶ A) (hq : q.hom.Finite)
    (hf : q.hom.Flat) (rk : ∀ x, q.hom.finrank x = m) (x : PrimeSpectrum R) :
    ∃ r : R, r ∉ x.asIdeal ∧
      ∀ {S B : CommRingCat.{0}} (s : S ⟶ B) (i : R ⟶ S) (j : A ⟶ B),
        q ≫ j = i ≫ s →
        (letI := i.hom.toAlgebra; IsLocalization.Away r S) →
        (letI := j.hom.toAlgebra; IsLocalization.Away (q r) B) → Based s m := by
  letI := q.hom.toAlgebra
  haveI : Module.Finite R A := hq
  haveI : Module.Flat R A := hf
  obtain ⟨r, hr, ⟨b⟩⟩ := basis_away (M := A) (m := m) rk x
  obtain ⟨w, hw⟩ := Selected.elements b
  refine ⟨r, hr, ?_⟩
  intro S B s i j h hi hj
  letI := i.hom.toAlgebra
  letI := j.hom.toAlgebra
  letI := s.hom.toAlgebra
  letI := (q ≫ j).hom.toAlgebra
  haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun y =>
    ConcreteCategory.congr_hom h y
  haveI : IsLocalization.Away r S := hi
  haveI : IsLocalizedModule.Away r (IsScalarTower.toAlgHom R A B).toLinearMap := by
    apply isLocalizedModule_iff_isLocalization.mpr
    rw [Algebra.algebraMapSubmonoid,Submonoid.map_powers]
    exact hj
  obtain ⟨c,-⟩ := hw (Cartesian.of_base (IsLocalizedModule.isBaseChange (.powers r) S
    (IsScalarTower.toAlgHom R A B).toLinearMap)) (IsLocalization.Away.algebraMap_isUnit r)
  exact ⟨c⟩

variable {D W : Scheme.{0}} (p : Y ⟶ X) [IsFinite p] [IsLocallyNoetherian X]
    {a : D ⟶ Y} {b : D ⟶ W} {o : W ⟶ X} [IsOpenImmersion o]
    (sq : IsPullback a b p o) [Flat b] (rk : ∀ x, b.finrank x = m)

include sq rk in
theorem near (x : X) (hx : x ∈ o.opensRange) :
    ∃ (V : X.Opens), IsAffineOpen V ∧ x ∈ V ∧ V ≤ o.opensRange ∧ Based (p.app V) m := by
  obtain ⟨_,⟨U,hU,rfl⟩,hxU,hu⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx o.opensRange.isOpen
  obtain ⟨y,rfl⟩ := show x ∈ Set.range hU.fromSpec by rw [hU.range_fromSpec]; exact hxU
  haveI := IsLocallyNoetherian.component_noetherian (X := X) ⟨U,hU⟩
  obtain ⟨hf,hr⟩ := chart_rank p sq rk U hU hu
  obtain ⟨r,hy,h⟩ := based_away (p.app U) (p.finite_app _ hU) hf hr y
  refine ⟨X.basicOpen r,hU.basicOpen _,?_,(X.basicOpen_le r).trans hu,?_⟩
  · change y ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen r
    rw [hU.fromSpec_preimage_basicOpen]
    exact hy
  · exact h _ (X.presheaf.map (homOfLE (X.basicOpen_le r)).op)
      (Y.presheaf.map (homOfLE (p.preimage_mono (X.basicOpen_le r))).op)
      (p.naturality _).symm (hU.isLocalization_basicOpen r) (loc_preimage p hU r)

include sq rk in
theorem avoid : o.opensRange ≤ (sheaf p m).support.compl := by
  intro x hx
  obtain ⟨V,hV,hxV,-,hb⟩ := near p sq rk x hx
  letI := (p.app V).hom.toAlgebra
  obtain ⟨e⟩ := hb
  intro h
  have he : (sheaf p m).ideal ⟨V,hV⟩ = ⊤ := minors_top e
  have h' := (sheaf p m).supportSet_subset_zeroLocus ⟨V,hV⟩ h
  rw [he] at h'
  simp [hxV] at h'

end
end ConjectureE.BrauerGeometry.Minors
