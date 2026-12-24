import ConjectureE.Hypersurface.FibreSmoothness
import Mathlib.RingTheory.DualNumber

/-! # Tangent vectors in affine smooth coordinates -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped KaehlerDifferential TensorProduct
namespace ConjectureE.Hypersurface
open SmoothDimension KaehlerDifferential TensorProduct TrivSqZeroExt
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 190000
set_option maxRecDepth 3500

variable {R A B E : Type} [CommRing R] [CommRing A] [CommRing B] [Field E] {m n : ℕ}

theorem cotangent_basis (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Nontrivial A] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n R A] :
    ∃ (t : Fin n → A) (b : Module.Basis (Fin n) A Ω[A⁄R]), ∀ i, b i = D R A (t i) := by
  haveI H : Algebra.IsStandardSmooth R A := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  obtain ⟨I,b,hb⟩ := (Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential.mp H).2
  haveI := Module.Finite.finite_basis b
  letI := Fintype.ofFinite I
  have h : Fintype.card I = n := (Module.finrank_eq_card_basis b).symm.trans
    (Module.finrank_eq_of_rank_eq
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n))
  let e := Fintype.equivFinOfCardEq h
  choose t ht using fun i : I => hb (Set.mem_range_self i)
  exact ⟨t ∘ e.symm,b.reindex e,fun i => (b.reindex_apply e i).trans (ht _).symm⟩

theorem coordinate_derivations (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [Nontrivial A] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n R A] :
    ∃ (t : Fin n → A) (δ : Fin n → Derivation R A A),
      ∀ i j, δ i (t j) = if i = j then 1 else 0 := by
  obtain ⟨t,b,hb⟩ := cotangent_basis R A n
  refine ⟨t,fun i => (b.coord i).compDer (D R A),fun i j => ?_⟩
  change b.coord i (D R A (t j)) = _
  rw [← hb,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  simp only [eq_comm]

abbrev Dual (E : Type) := TrivSqZeroExt E E
abbrev red (E : Type) [CommRing E] : Dual E →+* E := (fstHom E E E).toRingHom
abbrev constJet (E : Type) [CommRing E] := inlHom E E

theorem red_const : (red E).comp (constJet E) = RingHom.id E := RingHom.ext fun _ => rfl

instance dual_subsingleton : Subsingleton (Spec (.of (Dual E))) := by
  constructor
  intro x y
  apply PrimeSpectrum.ext
  ext a
  rcases TrivSqZeroExt.isUnit_or_isNilpotent a with h | h
  · have H (z : PrimeSpectrum (Dual E)) : a ∉ z.asIdeal :=
      fun ha => z.2.ne_top (Ideal.eq_top_of_isUnit_mem _ ha h)
    exact iff_of_false (H x) (H y)
  · obtain ⟨n,hn⟩ := h
    exact iff_of_true (x.2.isRadical ⟨n,hn.symm ▸ x.asIdeal.zero_mem⟩)
      (y.2.isRadical ⟨n,hn.symm ▸ y.asIdeal.zero_mem⟩)

section
variable {E : Type} [CommRing E]

def jet [Algebra R A] (e : A →+* E) (δ : Derivation R A A) : A →+* Dual E where
  toFun x := (e x,e (δ x))
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · simp
    · change e (δ (x*y)) = e x * e (δ y) + e (δ x) * e y
      rw [δ.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,mul_comm (e y)]

theorem jet_red [Algebra R A] (e : A →+* E) (δ : Derivation R A A) :
    (red E).comp (jet e δ) = e := RingHom.ext fun _ => rfl

theorem jet_base [Algebra R A] (e : A →+* E) (δ : Derivation R A A) :
    (jet e δ).comp (algebraMap R A) = (constJet E).comp (e.comp (algebraMap R A)) := by
  ext a
  · rfl
  · change e (δ (algebraMap R A a)) = 0
    rw [Derivation.map_algebraMap,map_zero]

theorem jet_zero [Algebra R A] (e : A →+* E) (δ : Derivation R A A) {x : A}
    (h : e x = 0) (h' : e (δ x) = 0) : jet e δ x = 0 := TrivSqZeroExt.ext h h'

section
variable [Algebra R A] [Algebra A E] [Algebra R E] [IsScalarTower R A E]
    (j : A →+* Dual E) (hj : (red E).comp j = algebraMap A E)
    (hc : j.comp (algebraMap R A) = (constJet E).comp (algebraMap R E))

include hj hc in
theorem jet_derivation : ∃ δ : Derivation R A E, ∀ x, δ x = (j x).snd := by
  have H (a : A) : (j a).fst = algebraMap A E a := DFunLike.congr_fun hj a
  have C (r : R) : (j (algebraMap R A r)).snd = 0 :=
    congrArg snd (DFunLike.congr_fun hc r)
  have L (x y : A) : (j (x*y)).snd = x • (j y).snd + y • (j x).snd := by
    rw [map_mul,snd_mul,H,H,Algebra.smul_def (R := A),Algebra.smul_def (R := A)]
    change _ + (j x).snd * _ = _
    rw [mul_comm (j x).snd]
    rfl
  let l : A →ₗ[R] E := {
    toFun x := (j x).snd
    map_add' x y := by rw [map_add,snd_add]
    map_smul' r x := by
      rw [Algebra.smul_def,L,C,smul_zero,add_zero]
      exact IsScalarTower.algebraMap_smul A r _ }
  exact ⟨Derivation.mk' l L,fun _ => rfl⟩

end
end

section
variable [Algebra R A] [Algebra A E] [Algebra R E] [IsScalarTower R A E]

theorem jet_bound [Nontrivial A] [Algebra.IsStandardSmoothOfRelativeDimension m R A]
    (t : Fin n → A) (δ : Fin n → Derivation R A E)
    (h : ∀ i j, δ i (t j) = if i = j then 1 else 0) : n ≤ m := by
  obtain ⟨_,b,_⟩ := cotangent_basis R A m
  let v (i) : E ⊗[A] Ω[A⁄R] := 1 ⊗ₜ[A] D R A (t i)
  have li : LinearIndependent E v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    let l := LinearMap.liftBaseChange E (δ i).liftKaehlerDifferential
    have H (j) : l (g j • v j) = if i = j then g j else 0 := by
      rw [map_smul]
      have e : l (v j) = δ i (t j) := by
        rw [show v j = _ from rfl,show l = _ from rfl,LinearMap.liftBaseChange_tmul,
          Derivation.liftKaehlerDifferential_comp_D,one_smul]
      rw [e,h,smul_eq_mul,mul_ite,mul_one,mul_zero]
    have eq := congrArg l hg
    rw [map_sum,map_zero] at eq
    simpa only [H,Finset.sum_ite_eq,Finset.mem_univ,if_true] using eq
  haveI := Module.Finite.of_basis (b.baseChange E)
  simpa only [Module.finrank_eq_card_basis (b.baseChange E),Fintype.card_fin] using
    li.fintype_card_le_finrank

end

theorem bounded_lifts {c : R →+* A} (hc : c.IsStandardSmoothOfRelativeDimension m)
    (e : A →+* E) (t : Fin n → A) (j : Fin n → A →+* Dual E)
    (hj : ∀ i, (red E).comp (j i) = e)
    (hb : ∀ i, (j i).comp c = (constJet E).comp (e.comp c))
    (h : ∀ i l, (j i (t l)).snd = if i = l then 1 else 0) : n ≤ m := by
  letI := c.toAlgebra
  letI := e.toAlgebra
  letI := (e.comp c).toAlgebra
  haveI : IsScalarTower R A E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := e.domain_nontrivial
  haveI := hc.toAlgebra
  choose δ hδ using fun i => jet_derivation (R := R) (j i) (hj i) (hb i)
  apply jet_bound t δ
  intro i l
  rw [hδ,h]

end
end ConjectureE.Hypersurface
