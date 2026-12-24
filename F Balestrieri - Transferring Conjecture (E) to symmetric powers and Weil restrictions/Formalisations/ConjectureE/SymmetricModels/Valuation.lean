import ConjectureE.DivisionTheory.DivisionEtaleSmooth

/-! # Inertia fixes the points of a finite étale cover over a proper base -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

section
variable [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K]

theorem trait_ext (p : Y ⟶ X) [IsSeparated p] (a b : space R ⟶ Y)
    (h : a ≫ p = b ≫ p) (e : spec (algebraMap R K) ≫ a = spec (algebraMap R K) ≫ b) :
    a = b := by
  let c : ValuativeCommSq p := {
    R := R
    K := K
    i₁ := spec (algebraMap R K) ≫ a
    i₂ := a ≫ p
    commSq := ⟨Category.assoc ..⟩ }
  exact congrArg CommSq.LiftStruct.l
    ((IsSeparated.valuativeCriterion p c).elim ⟨a,rfl,rfl⟩ ⟨b,e.symm,h.symm⟩)

theorem trait_extend (p : Y ⟶ X) [IsProper p] (a : space K ⟶ Y) (b : space R ⟶ X)
    (h : a ≫ p = spec (algebraMap R K) ≫ b) :
    ∃ z : space R ⟶ Y, spec (algebraMap R K) ≫ z = a ∧ z ≫ p = b := by
  let c : ValuativeCommSq p := {
    R := R
    K := K
    i₁ := a
    i₂ := b
    commSq := ⟨h⟩ }
  have hc : (@UniversallyClosed) p := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  obtain ⟨z,hz,hz'⟩ := (hc.1 c).exists_lift
  exact ⟨z,hz,hz'⟩

theorem trait_inertia (p : Y ⟶ X) [IsProper p] (f : T ⟶ Y) [IsFinite f] [Etale f]
    (a : space K ⟶ T) (b : space R ⟶ X) (h : a ≫ f ≫ p = spec (algebraMap R K) ≫ b)
    (τ : R →+* R) (σ : K →+* K) (z : R →+* E)
    (hτ : spec τ ≫ b = b)
    (he : (algebraMap R K).comp τ = σ.comp (algebraMap R K))
    (hz : z.comp τ = z)
    (ha : spec σ ≫ a ≫ f = a ≫ f) :
    spec σ ≫ a = a := by
  obtain ⟨u,hu,eu⟩ := trait_extend (f ≫ p) a b h
  have hc : spec (algebraMap R K) ≫ spec τ = spec σ ≫ spec (algebraMap R K) := by
    rw [spec_comp,spec_comp,he]
  have hw : (spec τ ≫ u) ≫ f = u ≫ f := by
    apply trait_ext (K := K) p
    · simp only [Category.assoc,eu,hτ]
    rw [Category.assoc,← Category.assoc,hc]
    simp only [Category.assoc,← Category.assoc (spec (algebraMap R K)),hu,ha]
  have hu' := ProjectiveSpace.lifts_unique f _ _ hw (spec z) (by
    rw [← Category.assoc,spec_comp,hz])
  rw [← hu,← Category.assoc,← hc,Category.assoc,hu']

end

end
end ConjectureE.Symmetric
