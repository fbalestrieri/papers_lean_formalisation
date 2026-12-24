import ConjectureE.Hypersurface.SpreadSection

/-! # Cutting simply at a specified closed point -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hypersurface
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "G" => projGrading k n
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension

variable {u : Y ⟶ X} {j : X ⟶ Proj (projGrading k n)}
    {p : X ⟶ Spec (.of R)} {F : MvPolynomial (Fin (n+1)) R}

variable {m : ℕ}

/-- Binary homogenization on a specified affine coordinate chart. -/
def binary (i l : Fin (n+1)) (P : Polynomial k) : Poly k :=
  ∑ r ∈ Finset.range (P.natDegree+1), C (P.coeff r) * MvPolynomial.X l ^ r *
    MvPolynomial.X i ^ (P.natDegree-r)

theorem binary_homogeneous (i l : Fin (n+1)) (P : Polynomial k) :
    (binary i l P).IsHomogeneous P.natDegree := by
  refine IsHomogeneous.sum _ _ _ fun r hr => ?_
  have h := Finset.mem_range.mp hr
  have H := ((isHomogeneous_C _ (P.coeff r)).mul ((isHomogeneous_X k l).pow r)).mul
    ((isHomogeneous_X k i).pow (P.natDegree-r))
  simpa only [one_mul,zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ h)] using H

theorem binary_eval [Algebra k A] {v : Fin (n+1) → A} {i : Fin (n+1)} (hi : v i = 1)
    (l : Fin (n+1)) (P : Polynomial k) :
    eval₂Hom (algebraMap k A) v (binary i l P) = Polynomial.aeval (v l) P := by
  simp only [binary,map_sum,map_mul,map_pow,eval₂Hom_X',eval₂Hom_C,hi,one_pow,mul_one,
    Polynomial.aeval_eq_sum_range,Algebra.smul_def]

theorem simple_polynomial [CharZero k] [Algebra k A] [Algebra.FiniteType k A]
    (M : Ideal A) [M.IsMaximal] (δ : Derivation k A A) (a : A) (ha : δ a ∉ M) :
    ∃ P : Polynomial k, Polynomial.aeval a P ∈ M ∧ δ (Polynomial.aeval a P) ∉ M := by
  let L := A ⧸ M
  letI : Field L := Ideal.Quotient.field M
  haveI : Module.Finite k L := finite_of_finite_type_of_isJacobsonRing k L
  let e := Ideal.Quotient.mkₐ k M
  let P := minpoly k (e a)
  have he (Q : Polynomial k) : Polynomial.aeval a Q ∈ M ↔ Polynomial.aeval (e a) Q = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change e (Polynomial.aeval a Q) = 0 ↔ _
    rw [Polynomial.aeval_algHom_apply]
  have hp : Polynomial.aeval (e a) P = 0 := minpoly.aeval _ _
  have hs : P.Separable := Algebra.IsSeparable.isSeparable k (e a)
  refine ⟨P,(he P).mpr hp,?_⟩
  rw [Derivation.map_aeval,smul_eq_mul]
  exact Ideal.IsPrime.mul_notMem (inferInstanceAs M.IsPrime)
    (mt (he _).mp (hs.aeval_derivative_ne_zero hp)) ha

theorem coordinate_moves [Algebra k A] (a : Spec (.of A) ⟶ X) [Mono a] [Mono j]
    (v : Fin (n+1) → A) (i : Fin (n+1)) (hi : v i = 1)
    (hv : a ≫ j = affinePoint (algebraMap k A) v i hi) (M : Ideal A) [M.IsMaximal]
    (δ : Derivation k A A) (t : A) (ht : δ t = 1) :
    ∃ l, δ (v l) ∉ M := by
  let E := A ⧸ M
  letI : Field E := Ideal.Quotient.field M
  let e := Ideal.Quotient.mk M
  let g := jet e δ
  let b := (constJet E).comp e
  by_contra! h
  have H : g ∘ v = b ∘ v := by
    funext l
    exact TrivSqZeroExt.ext rfl (Ideal.Quotient.eq_zero_iff_mem.mpr (h l))
  have eq : sp g = sp b := by
    rw [← cancel_mono (a ≫ j),hv,sp,sp,affinePoint_natural,affinePoint_natural,
      show g.comp (algebraMap k A) = b.comp (algebraMap k A) from jet_base _ _]
    simp only [H]
  have ne := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (sp_inj eq) t)
  change e (δ t) = 0 at ne
  exact one_ne_zero ((map_one e).symm.trans ((congrArg e ht).symm.trans ne))

/-- Coordinates on an affine neighbourhood of a given point,
including the prime corresponding to that point. -/
structure Coordinates (j : X ⟶ Proj G) (x : X) where
  A : CommRingCat.{0}
  a : Spec A ⟶ X
  [isOpen : IsOpenImmersion a]
  z : Spec A
  at_point : a z = x
  r : k →+* A
  v : Fin (n+1) → A
  i : Fin (n+1)
  hi : v i = 1
  coord : a ≫ j = affinePoint r v i hi

attribute [instance] Coordinates.isOpen

namespace Coordinates

variable {x : X} (C : Coordinates j x)

abbrev eval := MvPolynomial.eval₂Hom C.r C.v

theorem over_base {p : X ⟶ Spec (.of k)} (hj : j ≫ projectiveStructure k n = p) :
    C.a ≫ p = sp C.r := by
  rw [← hj,← Category.assoc,C.coord,affinePoint_over]

theorem mem {F : Poly k} (hF : F.IsHomogeneous d) (hd : 0 < d) :
    x ∈ locus j F ↔ C.eval F ∈ C.z.asIdeal := by
  rw [mem_locus]
  refine (iff_of_eq (congrArg (fun y => j y ∉ Proj.basicOpen G F) C.at_point.symm)).trans ?_
  change C.z ∉ (C.a ≫ j) ⁻¹ᵁ Proj.basicOpen G F ↔ _
  rw [C.coord,affinePoint_homogeneous _ _ _ _ hd hF,PrimeSpectrum.mem_basicOpen,not_not]

theorem pad {F : Poly k} (hF : F.IsHomogeneous d) (h : d ≤ m) :
    ∃ G' : Poly k, G'.IsHomogeneous m ∧ C.eval G' = C.eval F := by
  refine ⟨F * MvPolynomial.X C.i ^ (m-d),?_,?_⟩
  · simpa only [one_mul,Nat.add_sub_of_le h] using
      hF.mul ((isHomogeneous_X k C.i).pow (m-d))
  · rw [map_mul,map_pow,eval,eval₂Hom_X',C.hi,one_pow,mul_one]

theorem exists_standard (j : X ⟶ Proj G)
    {p : X ⟶ Spec (.of k)} [SmoothOfRelativeDimension m p]
    (hj : j ≫ projectiveStructure k n = p) (x : X) :
    ∃ C : Coordinates j x, C.r.IsStandardSmoothOfRelativeDimension m := by
  obtain ⟨A,a,r,c,v,i,hi,ha,⟨z,hz⟩,he,hv,hr⟩ := coordinate_chart (m := m) j p x
  have h : c = r := by
    apply sp_inj
    rw [← he,← hj,← Category.assoc,hv,affinePoint_over]
  subst c
  exact ⟨⟨A,a,z,hz,r,v,i,hi,hv⟩,hr⟩

theorem simple [CharZero k] [Mono j] (hx : IsClosed {x})
    (hr : C.r.IsStandardSmoothOfRelativeDimension (m+1)) :
    ∃ (d : ℕ) (F : Poly k), F.IsHomogeneous d ∧ C.eval F ∈ C.z.asIdeal ∧
      Transverse C.r (C.eval F) C.z := by
  letI := C.r.toAlgebra
  haveI := hr.toAlgebra
  haveI : Algebra.IsStandardSmooth k C.A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (m+1)
  haveI := PrimeSpectrum.nontrivial C.z
  obtain ⟨t,δ,hδ⟩ := coordinate_derivations k C.A (m+1)
  haveI : C.z.asIdeal.IsMaximal := by
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal C.z).mp
    have H := hx.preimage C.a.continuous
    have eq : C.a ⁻¹' ({x} : Set X) = {C.z} := by
      ext y
      change C.a y = x ↔ y = C.z
      exact ⟨fun h => C.a.isOpenEmbedding.injective (h.trans C.at_point.symm),
        fun h => (congrArg C.a h).trans C.at_point⟩
    rw [eq] at H
    exact H
  obtain ⟨l,hl⟩ := coordinate_moves C.a C.v C.i C.hi C.coord C.z.asIdeal (δ 0) (t 0)
    (by simp [hδ])
  obtain ⟨P,hP,hne⟩ := simple_polynomial C.z.asIdeal (δ 0) (C.v l) hl
  refine ⟨_,_,binary_homogeneous C.i l P,?_,?_⟩
  · change eval₂Hom (algebraMap k C.A) C.v _ ∈ _
    rwa [binary_eval C.hi]
  · refine ⟨δ 0,?_⟩
    change δ 0 (eval₂Hom (algebraMap k C.A) C.v _) ∉ _
    rwa [binary_eval C.hi]

end Coordinates

end
end ConjectureE.Hypersurface
