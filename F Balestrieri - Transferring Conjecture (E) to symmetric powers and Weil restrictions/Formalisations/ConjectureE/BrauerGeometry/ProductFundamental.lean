import ConjectureE.BrauerGeometry.ProductAxes

/-! # The pointed étale fundamental group of an ordered power -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal EtaleScheme SheafLift
variable {k ι : Type} [Field k] {X V T U Y Z : Scheme.{0}}
    {p : X ⟶ space k} {s : T ⟶ space k} {π : ι → (T ⟶ X)}
    {t : space k ⟶ T} {x : space k ⟶ X}

namespace Product
variable [Finite ι] [IsAlgClosed k] [Smooth s] (e : k →+* ℂ) (h : Product p s π)
    (hx : x ≫ p = 𝟙 _) (ht : t ≫ s = 𝟙 _) (hπ : ∀ i, t ≫ π i = x)

include h e hx ht hπ

/-- The projections realise the isomorphism with the direct product.
The point of the ordered power is the prescribed diagonal point. -/
theorem bijective : Function.Bijective
    (fun g : Fundamental t => fun i => pushFundamental (π i) (hπ i) g) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro a b eq
    have H (S : Finset ι) : h.partialAction hx ht hπ S a = h.partialAction hx ht hπ S b := by
      induction S using Finset.induction_on with
      | empty => rw [h.partial_empty,h.partial_empty]
      | @insert i S hi ih =>
        rw [h.partial_insert hx ht hπ e S i hi,h.partial_insert hx ht hπ e S i hi,
          h.partial_singleton,h.partial_singleton,
          show pushFundamental (π i) (hπ i) a = _ from congrFun eq i,ih]
    simpa only [partial_all] using H Finset.univ
  intro u
  have H (S : Finset ι) : ∃ g : Fundamental t,
      ∀ i, pushFundamental (π i) (hπ i) g = if i ∈ S then u i else 1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨g,hg⟩ := ih
      refine ⟨pushFundamental (h.axis hx i) (h.axis_point hx ht hπ i) (u i) * g,?_⟩
      intro j
      rw [map_mul,h.axis_push hx ht hπ,hg]
      by_cases hj : j = i
      · subst j
        simp [hi]
      simp [hj]
  obtain ⟨g,hg⟩ := H Finset.univ
  exact ⟨g,funext (fun i => (hg i).trans (if_pos (Finset.mem_univ _)))⟩

variable [DecidableEq ι]

theorem commute {i j : ι} (hij : i ≠ j) (g₁ g₂ : Fundamental x) :
    Commute (pushFundamental (h.axis hx i) (h.axis_point hx ht hπ i) g₁)
      (pushFundamental (h.axis hx j) (h.axis_point hx ht hπ j) g₂) := by
  apply (h.bijective e hx ht hπ).injective
  funext l
  simp only [map_mul,h.axis_push hx ht hπ]
  by_cases H : l = i
  · subst l
    simp [hij]
  simp [H]

theorem trivial {G : Type*} [Group G] (ρ : Fundamental t →* G)
    (hρ : ∀ i g, ρ (pushFundamental (h.axis hx i) (h.axis_point hx ht hπ i) g) = 1) :
    ρ = 1 := by
  letI : Fintype ι := Fintype.ofFinite ι
  ext g
  have H (S : Finset ι) : ρ (h.partialAction hx ht hπ S g) = 1 := by
    induction S using Finset.induction_on with
    | empty => rw [h.partial_empty,map_one]
    | @insert i S hi ih =>
      rw [h.partial_insert hx ht hπ e S i hi,h.partial_singleton,map_mul,hρ,ih,mul_one]
  simpa only [partial_all] using H Finset.univ

end Product

end
end ConjectureE.BrauerGeometry.Ordered
