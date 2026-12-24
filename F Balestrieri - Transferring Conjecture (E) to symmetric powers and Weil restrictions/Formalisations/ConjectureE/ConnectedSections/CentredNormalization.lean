import Mathlib.RingTheory.KrullDimension.Field
import ConjectureE.ConnectedSections.HomogeneousSplitting
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! # Noether normalization of the section, centred at the vertex -/

open MvPolynomial
namespace ConjectureE.ConnectedSections
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {n : ℕ}

theorem translate_bijective (a : Fin n → k) :
    Function.Bijective (aeval fun i => X i - C (a i) : MvPolynomial (Fin n) k →ₐ[k] _) := by
  let f : MvPolynomial (Fin n) k →ₐ[k] _ := aeval fun i => X i - C (a i)
  let g : MvPolynomial (Fin n) k →ₐ[k] _ := aeval fun i => X i + C (a i)
  have he : f.comp g = AlgHom.id k _ := by ext; simp [f,g]
  have eh : g.comp f = AlgHom.id k _ := by ext; simp [f,g]
  exact ⟨(show Function.LeftInverse g f from fun x => DFunLike.congr_fun eh x).injective,
    (show Function.RightInverse g f from fun x => DFunLike.congr_fun he x).surjective⟩

theorem centred_normalization [Algebra.FiniteType k R] (F : Ideal R) (hne : F ≠ ⊤)
    (e : R →ₐ[k] k) :
    ∃ (s : ℕ) (h : MvPolynomial (Fin s) k →+* R),
      Function.Injective ((Ideal.Quotient.mk F).comp h) ∧
      ((Ideal.Quotient.mk F).comp h).Finite ∧ ∀ i, e (h (X i)) = 0 := by
  letI : Nontrivial (R ⧸ F) := Ideal.Quotient.nontrivial_iff.mpr hne
  obtain ⟨s,g,hg,fg⟩ := exists_finite_inj_algHom_of_fg k (R ⧸ F)
  choose r hr using fun i => Ideal.Quotient.mk_surjective (g (X i))
  let a := fun i => e (r i)
  let t : MvPolynomial (Fin s) k →ₐ[k] MvPolynomial (Fin s) k := aeval fun i => X i - C (a i)
  let h := (aeval r).comp t
  have H : (Ideal.Quotient.mkₐ k F).comp (aeval r) = g := by
    ext i
    simp only [AlgHom.comp_apply,aeval_X,Ideal.Quotient.mkₐ_eq_mk,hr]
  have eq : (Ideal.Quotient.mk F).comp h.toRingHom = g.toRingHom.comp t.toRingHom :=
    congrArg AlgHom.toRingHom (congrArg (fun u => u.comp t) H)
  have bij : Function.Bijective t := translate_bijective a
  refine ⟨s,h.toRingHom,?_,?_,?_⟩
  · rw [eq]; exact hg.comp bij.1
  · rw [eq]; exact (show g.toRingHom.Finite from fg).comp
      (RingHom.Finite.of_surjective _ bij.2)
  · intro i
    change e (h (X i)) = 0
    simp [h,t,a]

omit [Algebra k R] in
theorem finite_comap_lt {S : Type} [CommRing S] (g : S →+* R) (hg : g.Finite)
    {P Q : Ideal R} [P.IsPrime] (hp : P < Q) : P.comap g < Q.comap g := by
  letI := g.toAlgebra
  haveI := RingHom.finite_algebraMap.mp hg
  exact Ideal.IsIntegral.comap_lt_comap hp

omit [Algebra k R] in
theorem finite_quotient_comap_lt {S : Type} [CommRing S] {h : S →+* R}
    {F P Q : Ideal R} (fin : ((Ideal.Quotient.mk F).comp h).Finite)
    [P.IsPrime] (hf : F ≤ P) (hp : P < Q) : P.comap h < Q.comap h := by
  let q := Ideal.Quotient.mk F
  have H (I : Ideal R) (hi : F ≤ I) : (I.map q).comap q = I := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,Ideal.mk_ker,sup_eq_left.mpr hi]
  have H' : P.map q < Q.map q := by
    refine lt_of_le_of_ne (Ideal.map_mono hp.le) fun e => hp.ne ?_
    exact (H P hf).symm.trans ((congrArg (Ideal.comap q) e).trans (H Q (hf.trans hp.le)))
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime hf
  have hh := finite_comap_lt _ fin H'
  rw [← Ideal.comap_comap,← Ideal.comap_comap,H P hf,H Q (hf.trans hp.le)] at hh
  exact hh

omit [Algebra k R] in
theorem normalization_dim {h : MvPolynomial (Fin n) k →+* R}
    (fin : h.Finite) : ringKrullDim R ≤ n := by
  have H : StrictMono (PrimeSpectrum.comap h) := fun P Q hp =>
    finite_comap_lt h fin (P := P.asIdeal) (Q := Q.asIdeal) hp
  have le : ringKrullDim R ≤ ringKrullDim (MvPolynomial (Fin n) k) :=
    Order.krullDim_le_of_strictMono _ H
  rwa [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_fin] at le

theorem parameters_bound [IsNoetherianRing R] {f : R} (ne : f ≠ 0)
    (e : R →ₐ[k] k) (he : e f = 0) (hh : 3 ≤ (RingHom.ker e).height)
    {h : MvPolynomial (Fin n) k →+* R}
    (fin : ((Ideal.Quotient.mk (Ideal.span {f})).comp h).Finite) : 2 ≤ n := by
  haveI := RingHom.ker_isPrime e
  have H := height_le_ringKrullDim_quotient_add_spanFinrank
    ((Ideal.span_singleton_le_iff_mem (RingHom.ker e)).mpr (RingHom.mem_ker.mpr he))
  have hs : (Ideal.span {f}).spanFinrank = 1 := Submodule.spanFinrank_singleton ne
  have K := (WithBot.coe_le_coe.mpr hh).trans (H.trans
    (add_le_add_left (normalization_dim fin) _))
  rw [hs] at K
  by_contra! h
  interval_cases n <;> norm_num at K

theorem cone_no_split [IsDomain R] [Algebra.FiniteType k R]
    {σ : Type} [SetLike σ R] [AddSubgroupClass σ R] (G : ℕ → σ) [GradedRing G]
    {f : R} (hf : f ∈ G n) (hn : 0 < n) (ne : f ≠ 0)
    (e : R →ₐ[k] k) (he : e f = 0) (hh : 3 ≤ (RingHom.ker e).height)
    {I J P Q : Ideal R} (hI : I.IsHomogeneous G) (hJ : J.IsHomogeneous G)
    (prod : I * J ≤ (Ideal.span {f}).radical) (hi : f ∈ I) (hj : f ∈ J)
    (sum : RingHom.ker e ≤ (I ⊔ J).radical)
    [P.IsPrime] [Q.IsPrime] (hP : I ≤ P) (hQ : J ≤ Q)
    (lp : P < RingHom.ker e) (lq : Q < RingHom.ker e) : False := by
  haveI := Algebra.FiniteType.isNoetherianRing k R
  let F := Ideal.span {f}
  have H : F ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hi
  have H' : F ≤ J := (Ideal.span_singleton_le_iff_mem J).mpr hj
  obtain ⟨m,h,inj,fin,h0⟩ := centred_normalization F
    (ne_top_of_le_ne_top (RingHom.ker_ne_top e) (H.trans (hP.trans lp.le))) e
  have hm := parameters_bound ne e he hh fin
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have cop : IsRelPrime (X i : MvPolynomial (Fin m) k) (X j) :=
    X_prime.irreducible.isRelPrime_iff_not_dvd.mpr
      (fun h => absurd (congrArg Fin.val (X_dvd_X.mp h)) (by simp [i,j]))
  obtain ⟨_,a,ha,na⟩ := SetLike.lt_iff_le_and_exists.mp
    (finite_quotient_comap_lt fin (H.trans hP) lp)
  obtain ⟨_,b,hb,nb⟩ := SetLike.lt_iff_le_and_exists.mp
    (finite_quotient_comap_lt fin (H'.trans hQ) lq)
  refine radical_no_split G hf hn ne hI hJ prod hi hj inj fin
    (sum (RingHom.mem_ker.mpr (h0 i))) (sum (RingHom.mem_ker.mpr (h0 j)))
    (X_ne_zero _) cop ⟨a,sum ha,?_⟩ ⟨b,sum hb,?_⟩
  · exact fun hz => na (show h a ∈ P by
      exact (Ideal.radical_mono hP).trans (Ideal.IsPrime.radical inferInstance).le hz)
  · exact fun hz => nb (show h b ∈ Q by
      exact (Ideal.radical_mono hQ).trans (Ideal.IsPrime.radical inferInstance).le hz)

end
end ConjectureE.ConnectedSections
