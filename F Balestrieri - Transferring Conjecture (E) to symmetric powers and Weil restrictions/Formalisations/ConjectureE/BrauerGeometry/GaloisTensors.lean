import ConjectureE.BrauerGeometry.TensorForms
import ConjectureE.BrauerGeometry.GaloisSpan

/-! # All degree n forms from a spanning family of tensors -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

open scoped TensorProduct
open Twisted
variable {F H J : Twisted z ⊤ r} {m : ℕ}

namespace Veronese
variable {E : Twisted z ⊤ 1} {a b : Point z ⊤} {σ : a.R →+* S}

open MvPolynomial
variable (D : Coordinates E) (x : D.L.obj a) (e : Module.Basis (Fin (m+1)) a.R (E.obj a))

theorem universal_monomial (s : Fin (m+1) →₀ ℕ) :
    ∃ t : (E.power s.degree).obj a, powerEval (universal e) s.degree t = monomial s 1 := by
  induction s using Finsupp.induction₂ with
  | zero =>
    rw [map_zero]
    exact ⟨(1 : a.R),rfl⟩
  | add_single i z s _ hn ih =>
    clear hn
    induction z with
    | zero => rw [Finsupp.single_zero,add_zero]; exact ih
    | succ z hz =>
      rw [Finsupp.single_add,← add_assoc,map_add,Finsupp.degree_single]
      obtain ⟨t,ht⟩ := hz
      refine ⟨t ⊗ₜ[a.R] e i,?_⟩
      rw [powerEval_tmul,ht,universal_eq,show MvPolynomial.X i =
        monomial (Finsupp.single i 1) (1 : a.R) from rfl,monomial_mul,one_mul]

variable {D x} {L : Type} [Field L]

theorem Full.monomials (hx : Full D x) (s : Fin (m+1) →₀ ℕ) (hs : s.degree = n) :
    monomial s 1 ∈ Submodule.span a.R (Set.range (forms D x e)) := by
  have E := universal_monomial e s
  rw [hs] at E
  obtain ⟨t,ht⟩ := E
  rw [← ht]
  exact hx.forms_mem e t

theorem Full.mapped_monomials (hx : Full D x) (φ : a.R →+* L)
    (s : Fin (m+1) →₀ ℕ) (hs : s.degree = n) :
    monomial s 1 ∈ Submodule.span L (Set.range (Param.Veronese.mapped (forms D x e) φ)) := by
  have h : ∀ t ∈ Submodule.span a.R (Set.range (forms D x e)),
      MvPolynomial.map φ t ∈ Submodule.span L
        (Set.range (Param.Veronese.mapped (forms D x e) φ)) := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht => obtain ⟨i,rfl⟩ := ht; exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | smul a t _ ht =>
      rw [smul_eq_C_mul,map_mul,map_C,C_mul']
      exact Submodule.smul_mem _ _ ht
  simpa only [map_monomial,map_one] using h _ (hx.monomials e s hs)

/-- Arbitrary specialization of a full tensor coordinate system still
spans the entire space of degree n forms. -/
theorem Full.specialize (hx : Full D x) (φ : a.R →+* L) :
    Param.Veronese.Full (Param.Veronese.mapped (forms D x e) φ) n := by
  intro t ht
  rw [t.as_sum]
  apply Submodule.sum_mem
  intro s hs
  have e' : s.degree = n := by rw [Finsupp.degree_apply,← ht.degree_eq_sum_deg_support hs]
  have h := Submodule.smul_mem _ (MvPolynomial.coeff s t) (hx.mapped_monomials e φ s e')
  rwa [smul_eq_C_mul,C_mul_monomial,mul_one] at h

end Veronese
end Twist
end
end ConjectureE.Gabber
