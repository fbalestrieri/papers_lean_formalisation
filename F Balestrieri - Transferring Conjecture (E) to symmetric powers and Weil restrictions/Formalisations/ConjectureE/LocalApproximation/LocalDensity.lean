import ConjectureE.Infinitesimal.SquareZeroTriples
import ConjectureE.LocalApproximation.EtaleOpenness
import ConjectureE.CoverDescent.SmoothChart
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Zariski density of points over complete valued fields -/

open Filter Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {E : Type} [NontriviallyNormedField E] [CompleteSpace E]
variable {A R : Type} [CommRing A] [CommRing R] {ι : Type}

omit [CompleteSpace E] in
theorem avoid_polynomial (P : MvPolynomial ι E) (hp : P ≠ 0)
    (t : ι → E) {s : Set (ι → E)} (hs : s ∈ 𝓝 t) :
    ∃ x ∈ s, MvPolynomial.eval x P ≠ 0 := by
  by_contra! h
  rw [nhds_pi,Filter.mem_pi] at hs
  obtain ⟨I,_,U,hU,H⟩ := hs
  refine hp (MvPolynomial.funext_set U (fun i => infinite_of_mem_nhds (t i) (hU i)) ?_)
  intro x hx
  rw [map_zero]
  exact h x (H fun i _ => hx i (Set.mem_univ _))

theorem standard_divisor [Nontrivial R] [IsDomain A] [Algebra R A]
    (P : StandardEtalePresentation R A) (a : A) (ha : a ≠ 0) :
    ∃ b : R, b ≠ 0 ∧ a ∣ algebraMap R A b := by
  have hx : _root_.IsIntegral R P.x := ⟨P.f,P.monic_f,P.hasMap.1⟩
  have hi (F : Polynomial R) : _root_.IsIntegral R (Polynomial.aeval P.x F) := by
    induction F using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact hf.add hg
    | monomial n c => rw [Polynomial.aeval_monomial]; exact isIntegral_algebraMap.mul (hx.pow n)
  obtain ⟨F,n,he⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x a
  have hn : Polynomial.aeval P.x F ≠ 0 := by
    rw [← he]
    exact mul_ne_zero ha (P.hasMap.2.pow n).ne_zero
  obtain ⟨b,hb,d⟩ := (hi F).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hn)
  rw [← he] at d
  exact ⟨b,hb,dvd_trans (dvd_mul_right _ _) d⟩

/-- After shrinking an étale chart around the chosen point, avoiding one
nonzero polynomial downstairs forces every lift to avoid a given divisor. -/
theorem move_off_divisor [IsDomain A] (f : MvPolynomial ι E →+* A) (hf : f.Etale)
    (x : A →+* E) (hx : (x.comp f).comp MvPolynomial.C = RingHom.id E)
    (a : A) (ha : a ≠ 0) :
    ∃ y : A →+* E, (y.comp f).comp MvPolynomial.C = RingHom.id E ∧ y a ≠ 0 := by
  let R := MvPolynomial ι E
  letI : Algebra R A := f.toAlgebra
  haveI : Algebra.Etale R A := RingHom.etale_algebraMap.mp hf
  haveI := RingHom.ker_isPrime x
  obtain ⟨g,hg,h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker x)
  let B := Localization.Away g
  have hu : IsUnit (x g) := isUnit_iff_ne_zero.mpr hg
  have ng : g ≠ 0 := fun h => hu.ne_zero (by rw [h,map_zero])
  have nd := powers_le_nonZeroDivisors_of_noZeroDivisors ng
  haveI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B nd
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := B)
  obtain ⟨b,hb,d⟩ := standard_divisor P (algebraMap A B a)
    ((map_ne_zero_iff _ (IsLocalization.injective B nd)).mpr ha)
  let x' : B →+* E := IsLocalization.Away.lift g hu
  let t (i : ι) := (x.comp f) (MvPolynomial.X i)
  have he : x'.comp (algebraMap R B) = MvPolynomial.eval t := by
    rw [IsScalarTower.algebraMap_eq R A B,← RingHom.comp_assoc,
      show x'.comp (algebraMap A B) = x from RingHom.ext (IsLocalization.Away.lift_eq g hu)]
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [MvPolynomial.eval_C]
      exact DFunLike.congr_fun hx c
    · intro i
      exact (MvPolynomial.eval_X (f := t) i).symm
  have H := standard_open MvPolynomial.eval (fun b => MvPolynomial.continuous_eval b) t x' he
  obtain ⟨u,⟨y,ey⟩,ne⟩ := avoid_polynomial b hb t H
  refine ⟨y.comp (algebraMap A B),?_,?_⟩
  · rw [IsScalarTower.algebraMap_eq R A B,← RingHom.comp_assoc] at ey
    change ((y.comp (algebraMap A B)).comp (algebraMap R A)).comp MvPolynomial.C = _
    rw [ey]
    exact RingHom.ext fun c => MvPolynomial.eval_C c
  · intro hn
    obtain ⟨c,hc⟩ := d
    apply ne
    rw [← ey,RingHom.comp_apply,hc,map_mul,show y (algebraMap A B a) = 0 from hn,zero_mul]

open Infinitesimal
variable {X V : Scheme.{0}}

omit [CompleteSpace E] in
theorem point_chart (p : X ⟶ Spec (.of R)) [Smooth p] (x : Spec (.of E) ⟶ X)
    (r : R →+* E) (hx : x ≫ p = spec r) :
    ∃ (A : CommRingCat.{0}) (j : Spec A ⟶ X) (n : ℕ)
      (g : MvPolynomial (Fin n) R →+* A) (u : A →+* E),
      IsOpenImmersion j ∧ j ≫ p = spec (g.comp MvPolynomial.C) ∧ g.Etale ∧
        (u.comp g).comp MvPolynomial.C = r := by
  obtain ⟨A,j,f,n,hj,h,e,hf⟩ := SmoothDimension.chart_dimension p (x (IsLocalRing.closedPoint E))
  obtain ⟨u,hu⟩ := CoverDescent.affine_lift x j h
  obtain ⟨g,eg,hg⟩ := hf.exists_etale_mvPolynomial
  refine ⟨A,j,n,g,u,hj,by rwa [eg],hg,?_⟩
  have H : spec (u.comp f) = spec r := by
    rw [← spec_comp,← show j ≫ p = spec f from e,← Category.assoc,hu,hx]
  rw [RingHom.comp_assoc,eg]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective H)

/-- Every nonempty open in a smooth integral variety over a complete
nontrivially normed field with a rational point has a rational point. -/
theorem local_density [IsIntegral X] (p : X ⟶ Spec (.of E)) [Smooth p]
    (x : Spec (.of E) ⟶ X) (hx : x ≫ p = 𝟙 _)
    (i : V ⟶ X) [IsOpenImmersion i] [Nonempty V] :
    ∃ y : Spec (.of E) ⟶ V, y ≫ i ≫ p = 𝟙 _ := by
  obtain ⟨A,j,n,g,u,hj,he,hg,hu⟩ := point_chart p x (RingHom.id E)
    (hx.trans (Spec.map_id _).symm)
  haveI : Nonempty (Spec A) := ⟨spec u (IsLocalRing.closedPoint E)⟩
  haveI : IsDomain A := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion j)
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := (i.isOpenMap.isOpen_range.dense (Set.range_nonempty i)).inter_open_nonempty
    _ j.isOpenMap.isOpen_range (Set.range_nonempty j)
  have ho : IsOpen (j ⁻¹' Set.range i) := i.isOpenMap.isOpen_range.preimage j.continuous
  obtain ⟨_,⟨a,rfl⟩,hm,sub⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens
    (R := A)).isOpen_iff.mp ho z hz
  have ha : a ≠ 0 := fun h => (PrimeSpectrum.mem_basicOpen a z).mp hm
    (h.symm ▸ z.asIdeal.zero_mem)
  obtain ⟨y,hy,hn⟩ := move_off_divisor g hg u hu a ha
  have hr : Set.range (spec y ≫ j) ⊆ Set.range i := by
    rintro _ ⟨w,rfl⟩
    apply sub (a := spec y w)
    rw [SetLike.mem_coe,PrimeSpectrum.mem_basicOpen]
    change y a ∉ w.asIdeal
    rwa [Ideal.eq_bot_of_prime w.asIdeal,Ideal.mem_bot]
  refine ⟨IsOpenImmersion.lift i (spec y ≫ j) hr,?_⟩
  rw [← Category.assoc,IsOpenImmersion.lift_fac,Category.assoc,he,spec_comp,← RingHom.comp_assoc,hy]
  exact Spec.map_id _

end
end ConjectureE.LocalApproximation
