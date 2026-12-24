import Transfer.PicardFiniteness

/-! # The algebraic Brauer quotient in Lemma 2.1

Identify Br₁(X)/Br₀(X) with its image in Br(X)/Br₀(X).
This gives a direct quotient formulation of the finiteness hypothesis.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Transfer
open ZeroCycle Adelic GeometricModels Ultra Symmetric Infinitesimal SheafLift
open Brauer Lifting Adelic.Arithmetic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ space k)

/-- The kernel of restriction to an algebraic closure. -/
abbrev Br₁ (p : X ⟶ space k) : AddSubgroup (Br X) :=
  (brauerPullback (geometricProjection p)).ker

/-- Constants are algebraic since the Brauer group of the algebraic
closure vanishes. -/
theorem constants_le_algebraic : Br₀ p ≤ Br₁ p := by
  intro b hb
  obtain ⟨a,rfl⟩ := (mem_Br₀ p b).mp hb
  have sq : geometricProjection p ≫ p =
      geometricStructure p ≫ toBase k (AlgebraicClosure k) := pullback.condition
  have ha : brauerPullback (toBase k (AlgebraicClosure k)) a = 0 :=
    (fieldBr_subsingleton (AlgebraicClosure k)).elim _ _
  rw [Br₁,AddMonoidHom.mem_ker,← AddMonoidHom.comp_apply,← brauerPullback_comp,
    sq,brauerPullback_comp,AddMonoidHom.comp_apply,ha,map_zero]

/-- Restricting the subgroup of constants to Br₁ retains every constant. -/
def algebraicConstantsEquiv : (Br₀ p).addSubgroupOf (Br₁ p) ≃+ Br₀ p :=
  AddSubgroup.addSubgroupOfEquivOfLe (constants_le_algebraic p)

/-- Br₁(X)/Br₀(X) with the denominator regarded as a subgroup of Br₁(X). -/
abbrev AlgebraicQuotient (p : X ⟶ space k) :=
  (Br₁ p) ⧸ (Br₀ p).addSubgroupOf (Br₁ p)

def algebraicProjection : Br₁ p →+ AlgebraicModuloConstants p :=
  ((modConstants p).comp (Br₁ p).subtype).codRestrict (AlgebraicModuloConstants p)
    (fun b => ⟨b.val,b.property,rfl⟩)

theorem algebraicProjection_surjective : Function.Surjective (algebraicProjection p) := by
  rintro ⟨b,a,ha,rfl⟩
  exact ⟨⟨a,ha⟩,rfl⟩

theorem algebraicProjection_ker :
    (Br₀ p).addSubgroupOf (Br₁ p) = (algebraicProjection p).ker := by
  ext x
  rw [AddMonoidHom.mem_ker,← Subtype.val_inj]
  exact (QuotientAddGroup.eq_zero_iff (N := Br₀ p) x.val).symm

/-- The inclusion Br₁(X) → Br(X) induces an isomorphism of its quotient
by Br₀(X) with the subgroup used in Lemma 2.1. -/
def algebraicQuotientEquiv : AlgebraicQuotient p ≃+ AlgebraicModuloConstants p :=
  (QuotientAddGroup.quotientAddEquivOfEq (algebraicProjection_ker p)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (algebraicProjection p)
      (algebraicProjection_surjective p))

@[simp] theorem algebraicQuotientEquiv_mk (b : Br₁ p) :
    (algebraicQuotientEquiv p b).val = modConstants p b.val := rfl

theorem algebraicQuotient_finite_iff :
    Finite (AlgebraicQuotient p) ↔ Finite (AlgebraicModuloConstants p) :=
  (algebraicQuotientEquiv p).toEquiv.finite_iff

/-- Both conclusions of Lemma 2.1 under the direct quotient hypothesis. -/
theorem lemma_2_1_quotient [NumberField k] [IsProper p] (hp : Variety p)
    (fin : Finite (AlgebraicQuotient p)) :
    (∀ n : ℕ, 0 < n → ∀ x : Pic.H (geometricSpace p), n • x = 0 → x = 0) ∧
    ∀ n : ℕ, 0 < n → ∃ S : Set (Place k), S.Finite ∧
      (∀ w : FinitePlace k, (n : 𝓞 k) ∈ w.maximalIdeal.asIdeal → Place.finite w ∈ S) ∧
      ∀ v ∉ S, ∃ hv : v.isFin, Function.Bijective (reduceMap (dvd_refl n) (deg p v hv)) :=
  lemma_2_1 hp ((algebraicQuotient_finite_iff p).mp fin)

end
end ConjectureE.Transfer
