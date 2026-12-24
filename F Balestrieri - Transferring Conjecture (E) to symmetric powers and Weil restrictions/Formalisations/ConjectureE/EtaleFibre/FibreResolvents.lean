import ConjectureE.EtaleFibre.RationalSections
import ConjectureE.EtaleFibre.OrbitSums

/-! # Resolvents from finite actions of the étale fundamental group -/

open Polynomial
open scoped TensorProduct
namespace ConjectureE.EtaleFibre
open Hilbert
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {A Ω E : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field Ω] [Field E] [Algebra A Ω] [Algebra A E]

theorem outside_base (inj : Function.Injective (algebraMap A Ω))
    (C : Cover A) (z : Points C Ω) {b : C.B} {g : Fundamental A Ω}
    (moved : onFibre C g z b ≠ z b) : z b ∉ Set.range (algebraMap A Ω) := by
  rintro ⟨a,ha⟩
  have he : z (algebraMap A C.B a - b) = 0 := by
    rw [map_sub,AlgHom.commutes,ha,sub_self]
  have H := (pathOfIso g).vanishes inj C z he
  rw [map_sub,AlgHom.commutes,ha,sub_eq_zero] at H
  exact moved H.symm

theorem Path.polynomial (T : Path A Ω E) (inj : Function.Injective (algebraMap A Ω))
    (C : Cover A) (z : Points C Ω) (b : C.B) {R : Type} [CommRing R] (i : R →+* A)
    {F : R[X]} (he : eval₂ ((algebraMap A Ω).comp i) (z b) F = 0) :
    eval₂ ((algebraMap A E).comp i) (T.transport C z b) F = 0 := by
  have ev {K : Type} [Field K] [Algebra A K] (x : Points C K) :
      x (eval₂ ((algebraMap A C.B).comp i) b F) = eval₂ ((algebraMap A K).comp i) (x b) F := by
    rw [← AlgHom.coe_toRingHom,hom_eval₂]
    have h : x.toRingHom.comp ((algebraMap A C.B).comp i) = (algebraMap A K).comp i :=
      RingHom.ext fun a => x.commutes (i a)
    exact congrArg (fun f => eval₂ f (x b) F) h
  rw [← ev]
  exact T.vanishes inj C z ((ev z).trans he)

variable {G : Type} [Group G] {ι : Type} [Algebra (Parameters ι) A]

/-- In a principal affine chart, the orbit sum can be scaled to
an integral element without changing which loops fix its value. -/
theorem equation (inj : Function.Injective (algebraMap A Ω))
    (P : Parameters ι) [IsLocalization.Away P A] (ρ : Fundamental A Ω →* G)
    (ho : IsOpen (ρ.ker : Set (Fundamental A Ω))) (H : Subgroup G) (hne : ¬ρ.range ≤ H) :
    ∃ (C : Cover A) (z : Points C Ω) (b : C.B) (F : (Parameters ι)[X]), Obstruction F ∧
      (∀ g, ρ g ∈ H → onFibre C g z b = z b) ∧
      eval₂ ((algebraMap A Ω).comp (algebraMap (Parameters ι) A)) (z b) F = 0 := by
  let R := Parameters ι
  letI : Algebra R Ω := Algebra.compHom Ω (algebraMap R A)
  letI : IsScalarTower R A Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨C,z,b,hb,g,hg⟩ := moving_element ρ ho H hne
  have hi : IsIntegral A (z b) := (Algebra.IsIntegral.isIntegral (R := A) b).map z
  obtain ⟨s,hs⟩ := hi.exists_multiple_integral_of_isLocalization (Submonoid.powers P) (z b)
  let t := algebraMap R A s.val
  have u : IsUnit t := IsLocalization.map_units A s
  let d := algebraMap A C.B t * b
  have ed (x : Points C Ω) : x d = algebraMap A Ω t * x b := by
    rw [show d = _ from rfl,map_mul,AlgHom.commutes]
  have i : IsIntegral R (z d) := by
    rw [ed]
    change IsIntegral R (s.val • z b) at hs
    rw [Algebra.smul_def] at hs
    exact hs
  have n : z d ∉ Set.range (algebraMap R Ω) := by
    have nd : onFibre C g z d ≠ z d := by
      rw [ed,ed,ne_eq,(u.map (algebraMap A Ω)).mul_right_inj]
      exact hg
    rintro ⟨a,ha⟩
    exact outside_base inj C z nd ⟨algebraMap R A a,ha⟩
  refine ⟨C,z,d,_,obstruction_minpoly i n,?_,minpoly.aeval R (z d)⟩
  intro l hl
  rw [ed,ed,hb l hl]

/-- Membership of the specialized image in H makes the transported
value Galois invariant. Its equation therefore has a rational root. -/
theorem detect_section (inj : Function.Injective (algebraMap A Ω))
    (P : Parameters ι) [IsLocalization.Away P A] (ρ : Fundamental A Ω →* G)
    (ho : IsOpen (ρ.ker : Set (Fundamental A Ω))) (H : Subgroup G) (hne : ¬ρ.range ≤ H) :
    ∃ F : (Parameters ι)[X], Obstruction F ∧ ∀ (t : ι → ℚ) (q : A →+* ℚ),
      q.comp (algebraMap (Parameters ι) A) = MvPolynomial.eval t → ∀ T : RationalPath Ω q,
      (ρ.comp (sectionAt q T)).range ≤ H →
      ∃ r : ℚ, eval r (F.map (MvPolynomial.eval t)) = 0 := by
  obtain ⟨C,z,b,F,hf,hb,he⟩ := equation inj P ρ ho H hne
  refine ⟨F,hf,?_⟩
  intro t q hq T ht
  letI := residueAlgebra q
  let e := pathOfIso T
  have fix (σ : Absolute) : σ (e.transport C z b) = e.transport C z b := by
    have Hσ : ρ (sectionAt q T σ) ∈ H := ht ⟨σ,rfl⟩
    exact (sectionAt_apply q T σ C z b).symm.trans (e.agree inj C _ _ (hb _ Hσ))
  obtain ⟨r,hr⟩ := rational_of_fixed _ fix
  have he' := e.polynomial inj C z b _ he
  have ha : (algebraMap A Closure).comp (algebraMap (Parameters ι) A) =
      (algebraMap ℚ Closure).comp (MvPolynomial.eval t) := by
    rw [← hq]
    rfl
  change algebraMap ℚ Closure r = e.transport C z b at hr
  rw [ha,← hr,← eval₂_map,eval₂_at_apply] at he'
  exact ⟨r,(algebraMap ℚ Closure).injective (he'.trans (_root_.map_zero _).symm)⟩

end
end ConjectureE.EtaleFibre
