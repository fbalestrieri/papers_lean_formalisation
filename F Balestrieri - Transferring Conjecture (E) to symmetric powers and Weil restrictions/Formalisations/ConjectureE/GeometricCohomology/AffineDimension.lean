import ConjectureE.GeometricCohomology.IndependentEquations

/-! # Dimension lower bounds for the common zero scheme of several equations -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

open ConjectureEGeometry.CorrespondenceCycles
variable {r : ℕ} {u : Y ⟶ X}

/-- The expected lower bound on every nonempty affine intersection
inside a finite-type domain. -/
theorem quotient_lower (k : Type) [Field k] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (f : Fin r → A)
    [Nontrivial (A ⧸ Ideal.span (Set.range f))]
    (ha : ringKrullDim A = ↑(m+r)) :
    ↑m ≤ ringKrullDim (A ⧸ Ideal.span (Set.range f)) := by
  haveI := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨P,hP,h⟩ := Ideal.exists_le_maximal _ (Ideal.Quotient.nontrivial_iff.mp
    (inferInstance : Nontrivial (A ⧸ Ideal.span (Set.range f))))
  have he : (Set.range f).encard ≤ r := by
    rw [← Set.image_univ]
    simpa using (Set.encard_image_le (f := f) (s := Set.univ))
  have hl := Ideal.height_le_ringKrullDim_quotient_add_encard (p := P) _ (Ideal.span_le.mp h)
  rw [height_maximal_finiteType_domain k A,ha] at hl
  have hm := hl.trans (add_le_add_right (WithBot.coe_mono he) _)
  generalize ringKrullDim (A ⧸ Ideal.span (Set.range f)) = d at *
  induction d using WithBot.recBotCoe with
  | bot => simp at hm
  | coe x =>
    rw [← WithBot.coe_add,← WithBot.coe_natCast,WithBot.coe_le_coe,Nat.cast_add] at hm
    rw [← WithBot.coe_natCast,WithBot.coe_le_coe]
    exact (ENat.add_le_add_iff_right (ENat.coe_ne_top r)).mp hm

abbrev eqIdeal (f : Fin r → A) := Ideal.span (Set.range f)
abbrev eqQuotient (f : Fin r → A) := A ⧸ eqIdeal f
abbrev equationsIn (f : Fin r → A) := sp (Ideal.Quotient.mk (eqIdeal f))

theorem factors_equations (f : Fin r → A) (b : A →+* B) :
    Factors (equationsIn f) (sp b) ↔ ∀ i, b (f i) = 0 := by
  constructor
  · rintro ⟨u,hu⟩ i
    obtain ⟨g,rfl⟩ := sp_surjective u
    rw [equationsIn,sp_comp] at hu
    rw [← sp_inj hu,RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _)),map_zero]
  · intro h
    have H : eqIdeal f ≤ RingHom.ker b := by
      apply Ideal.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact h a
    exact ⟨sp (Ideal.Quotient.lift _ b (fun _ hx => RingHom.mem_ker.mp (H hx))),sp_comp _ _⟩

instance equationsIn_closed (f : Fin r → A) : IsClosedImmersion (equationsIn f) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

theorem ZeroScheme.quotient_square [Mono u] {F : Fin r → MvPolynomial (Fin (n+1)) R}
    {q : X ⟶ Spec (.of R)} (H : ZeroScheme u j q F)
    {a : Spec (.of A) ⟶ X} {b : R →+* A}
    {c : k →+* A} {v : Fin (n+1) → A} {l : Fin (n+1)} {h : v l = 1}
    (hb : a ≫ q = sp b) (hc : a ≫ j = affinePoint c v l h) :
    ∃ w, IsPullback w (equationsIn (fun i => eval₂Hom b v (F i))) u a := by
  apply square_of_factors
  intro B x
  obtain ⟨t,rfl⟩ := sp_surjective x
  rw [factors_equations,H.affine hb hc]

theorem affine_lower [Infinite k] [IsDomain A]
    (p : Spec (.of A) ⟶ Spec (.of k)) [SmoothOfRelativeDimension (m+r) p]
    (f : Fin r → A) [Nonempty (Spec (.of (eqQuotient f)))] :
    ↑m ≤ topologicalKrullDim (Spec (.of (eqQuotient f))) := by
  letI : Algebra k A := (Spec.preimage p).hom.toAlgebra
  haveI : Algebra.FiniteType k A := by
    apply RingHom.finiteType_algebraMap.mp
    change (Spec.preimage p).hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := Spec.preimage p)).mp
    rw [Spec.map_preimage]
    haveI := SmoothOfRelativeDimension.smooth (m+r) p
    infer_instance
  haveI : Nontrivial (eqQuotient f) := by
    obtain ⟨x⟩ := ‹Nonempty (Spec (.of (eqQuotient f)))›
    exact (Ideal.Quotient.mk x.asIdeal).domain_nontrivial
  have ht := field_dimension (n := m+r) p
  change topologicalKrullDim (PrimeSpectrum A) = _ at ht
  change ↑m ≤ topologicalKrullDim (PrimeSpectrum (eqQuotient f))
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at ht ⊢
  exact quotient_lower k f ht

end
end ConjectureE.GeometricCohomology
