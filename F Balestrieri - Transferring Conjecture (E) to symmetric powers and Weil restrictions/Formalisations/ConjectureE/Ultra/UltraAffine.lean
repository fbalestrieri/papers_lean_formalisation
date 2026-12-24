import ConjectureE.Ultra.UltraRings
import Mathlib.RingTheory.FinitePresentation

/-! # Descent of points over an ultraproduct through a finite presentation -/

open Filter MvPolynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {ι k A B : Type} [Field k] [CommRing A] [CommRing B]
    (U : Ultrafilter ι) {L : ι → Type} [∀ i, CommRing (L i)]

/-- A fixed finite set of coordinates detects equality of points,
uniformly in the target ring. -/
theorem tests (b : k →+* B) (hb : b.FiniteType) :
    ∃ t : Finset B, ∀ {E : Type} [CommRing E] (x y : B →+* E),
      x.comp b = y.comp b → (∀ i ∈ t, x i = y i) → x = y := by
  classical
  letI := b.toAlgebra
  obtain ⟨n,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (show Algebra.FiniteType k B from hb)
  refine ⟨Finset.univ.image (fun i => q (X i)),?_⟩
  intro E _ x y h e
  have he : x.comp q.toRingHom = y.comp q.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · change x (q (C a)) = y (q (C a))
      rw [show q (C a) = b a from q.commutes a]
      exact DFunLike.congr_fun h a
    exact e _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  apply RingHom.ext
  intro z
  obtain ⟨a,rfl⟩ := hq z
  exact DFunLike.congr_fun he a

omit [CommRing B] in
theorem eventual_test (t : Finset B) (x y : ∀ i, B → L i)
    (e : ∀ z, mk U L (fun i => x i z) = mk U L (fun i => y i z)) :
    ∀ᶠ i in U, ∀ z ∈ t, x i z = y i z :=
  (Finset.eventually_all _).mpr fun z _ => (eq_iff U L).mp (e z)

/-- A family of homomorphisms out of a polynomial ring eventually
annihilates a fixed ideal if its ultraproduct does. -/
theorem factors {n : ℕ} (q : MvPolynomial (Fin n) k →+* A)
    (h : Function.Surjective q) (f : ∀ i, MvPolynomial (Fin n) k →+* L i)
    (x : A →+* Product U L) (hx : assemble U f = x.comp q) :
    ∀ᶠ i in U, ∃ y : A →+* L i, y.comp q = f i := by
  obtain ⟨t,ht⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker q)
  have he : ∀ᶠ i in U, ∀ p ∈ t, f i p = 0 := by
    refine (Finset.eventually_all _).mpr fun p hp => (zero_iff U L).mp ?_
    have hq : q p = 0 := by
      rw [← RingHom.mem_ker,← ht]
      exact Ideal.subset_span hp
    change assemble U f p = 0
    rw [hx,RingHom.comp_apply,hq,map_zero]
  obtain ⟨s,hs⟩ := h.hasRightInverse
  filter_upwards [he] with i hi
  have le : RingHom.ker q ≤ RingHom.ker (f i) := by
    rw [← ht]
    exact Ideal.span_le.mpr hi
  exact ⟨RingHom.liftOfRightInverse q s hs ⟨f i,le⟩,
    RingHom.liftOfRightInverse_comp q s hs ⟨f i,le⟩⟩

/-- A point over the ultraproduct comes from component points for
almost all indices. The chosen values are total functions so that
they can be compared on arbitrary fixed finite sets of elements. -/
theorem descend (a : k →+* A) (ha : a.FiniteType)
    (c : ∀ i, k →+* L i) (x : A →+* Product U L) (hc : x.comp a = assemble U c) :
    ∃ v : ∀ i, A → L i, (∀ z, mk U L (fun i => v i z) = x z) ∧
      ∀ᶠ i in U, ∃ y : A →+* L i, y.comp a = c i ∧ ∀ z, v i z = y z := by
  letI := a.toAlgebra
  obtain ⟨n,q,hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (show Algebra.FiniteType k A from ha)
  choose u hu using fun j => onto U L (x (q (X j)))
  let f (i : ι) := eval₂Hom (c i) (fun j => u j i)
  have h : assemble U f = x.comp q.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun t => ?_) (fun j => ?_)
    · rw [assemble_apply]
      change mk U L (fun i => f i (C t)) = x (q (C t))
      simp only [f,eval₂Hom_C,show q (C t) = a t from q.commutes t]
      exact (DFunLike.congr_fun hc t).symm
    rw [assemble_apply]
    simpa only [f,eval₂Hom_X',RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] using hu j
  have hs' := hq
  choose s hs using hs'
  refine ⟨fun i z => f i (s z),fun z => ?_,?_⟩
  · exact (DFunLike.congr_fun h (s z)).trans (congrArg x (hs z))
  filter_upwards [factors U q.toRingHom hq f x h] with i hi
  obtain ⟨y,hy⟩ := hi
  refine ⟨y,RingHom.ext fun t => ?_,fun z => ?_⟩
  · change y (a t) = c i t
    rw [← show q (C t) = a t from q.commutes t]
    exact (DFunLike.congr_fun hy (C t)).trans (eval₂Hom_C _ _ _)
  exact (DFunLike.congr_fun hy (s z)).symm.trans (congrArg y (hs z))

end
end ConjectureE.Ultra
