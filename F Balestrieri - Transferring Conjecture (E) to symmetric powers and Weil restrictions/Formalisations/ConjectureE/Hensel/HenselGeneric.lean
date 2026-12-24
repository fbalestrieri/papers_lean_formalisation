import ConjectureE.Hensel.HenselDiagram

/-! # Cyclic tests at the generic point of a valuation ring -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hensel
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {A B F G K L k : Type} [CommRing A] [IsDomain A]
    [ValuationRing A] [CommRing B] [HenselianLocalRing B] [Field F] [Field G]
    [Field K] [Field L] [Field k] [Algebra A K] [IsFractionRing A K] [Algebra F G]

theorem prolong (q : X ⟶ space k) [IsProper q] (p : space K ⟶ X)
    (b : k →+* A) (h : p ≫ q = spec ((algebraMap A K).comp b)) :
    ∃ x : space A ⟶ X, spec (algebraMap A K) ≫ x = p := by
  let sq : ValuativeCommSq q := ⟨A,K,p,spec b,⟨by
    change p ≫ q = spec (algebraMap A K) ≫ spec b
    rw [spec_comp,h]⟩⟩
  have hc : (@UniversallyClosed : MorphismProperty Scheme) q := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  letI : sq.commSq.HasLift := hc.1 sq
  exact ⟨sq.commSq.lift,sq.commSq.fac_left⟩

/-- Properness produces the integral point. Its two lifts over the
larger ring restrict to the required conjugate pair in the generic fibre. -/
theorem generic_pair (q : X ⟶ space k) [IsProper q] (D : CyclicDiagram X)
    (p : space K ⟶ X) (b : k →+* A) (h : p ≫ q = spec ((algebraMap A K).comp b))
    (j : A →+* B) (a : A →+* F) (π : B →+* G) (hp : Function.Surjective π)
    (red : π.comp j = (algebraMap F G).comp a)
    (σ : B →+* B) (fixed : σ.comp j = j)
    (τ : G →ₐ[F] G) (e : π.comp σ = τ.toRingHom.comp π)
    (c : AlgebraicClosure F →ₐ[F] G)
    (v : B →+* L) (i : K →+* L) (s : L →+* L)
    (ev : v.comp j = i.comp (algebraMap A K)) (es : v.comp σ = s.comp v) :
    ∃ (y : space L ⟶ D.T) (z : space L ⟶ D.V),
      y ≫ D.f = spec i ≫ p ∧ z ≫ D.e ≫ pullback.fst D.f D.f = y ∧
        z ≫ D.e ≫ pullback.snd D.f D.f = spec s ≫ y := by
  obtain ⟨x,hx⟩ := prolong q p b h
  obtain ⟨y,z,hy,hz,hg⟩ := integral_pair D j a π hp red σ fixed τ e c x
  refine ⟨spec v ≫ y,spec v ≫ z,?_,?_,?_⟩
  · rw [Category.assoc,hy,spec_comp_assoc,ev,← spec_comp_assoc,hx]
  · rw [Category.assoc,hz]
  rw [Category.assoc,hg,spec_comp_assoc,es,spec_comp_assoc]

end
end ConjectureE.Hensel
