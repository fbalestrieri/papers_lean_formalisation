import ConjectureE.GeometricCohomology.Jets.RootBranch

/-! # Analytic inverse to standard étale coordinates -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
namespace Analytification
variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

variable {m : ℕ} [Algebra ℂ A]

abbrev coordinates (t : Fin m → A) (e : A →ₐ[ℂ] ℂ) : Fin m → ℂ := e ∘ t

theorem coordinates_continuous (t : Fin m → A) : Continuous (coordinates t) :=
  continuous_pi fun i => eval_continuous (t i)

/-- The local analytic inverse of an algebraic coordinate system. The same
neighbourhood works for the germ of every regular function on the chart. -/
structure CoordinateChart (t : Fin m → A) (e : A →ₐ[ℂ] ℂ) where
  map : OpenPartialHomeomorph (Fin m → ℂ) (A →ₐ[ℂ] ℂ)
  mem : coordinates t e ∈ map.source
  centre : map (coordinates t e) = e
  section_eq : ∀ᶠ u in 𝓝 (coordinates t e), coordinates t (map u) = u
  analytic : ∀ᶠ u in 𝓝 (coordinates t e), ∀ b : A, AnalyticAt ℂ (fun z => map z b) u

open Polynomial

abbrev Polys (m : ℕ) := MvPolynomial (Fin m) ℂ

variable [Algebra (Polys m) A] [IsScalarTower ℂ (Polys m) A]

def varTuple (A : Type) [CommRing A] (m : ℕ) [Algebra (Polys m) A] : Fin m → A :=
  fun i => algebraMap (Polys m) A (MvPolynomial.X i)

theorem coordinates_map (e : A →ₐ[ℂ] ℂ) :
    e.toRingHom.comp (algebraMap (Polys m) A) =
      MvPolynomial.eval (coordinates (varTuple A m) e) := by
  apply MvPolynomial.ringHom_ext
  · intro b
    rw [RingHom.comp_apply,← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ (Polys m) A]
    exact (e.commutes b).trans (MvPolynomial.eval_C _).symm
  · intro i
    exact (MvPolynomial.eval_X (f := coordinates (varTuple A m) e) _).symm

theorem coordinates_evaluate (e : A →ₐ[ℂ] ℂ) (b : A) (F : Polynomial (Polys m)) :
    evaluate F (coordinates (varTuple A m) e,e b) = e (aeval b F) := by
  unfold evaluate
  rw [← coordinates_map,← eval₂_map]
  exact (eval₂_at_apply e.toRingHom b).trans
    (congrArg e ((Polynomial.eval_map _ _).trans (aeval_def b F).symm))

variable (P : StandardEtalePresentation (Polys m) A)

abbrev pair (e : A →ₐ[ℂ] ℂ) := (coordinates (varTuple A m) e,e P.x)

theorem good_pair (e : A →ₐ[ℂ] ℂ) :
    evaluate P.f (pair P e) = 0 ∧ evaluate P.f.derivative (pair P e) ≠ 0 ∧
      evaluate P.g (pair P e) ≠ 0 := by
  unfold pair
  rw [coordinates_evaluate,coordinates_evaluate,coordinates_evaluate,P.hasMap.1,map_zero]
  exact ⟨rfl,((P.hasMap.isUnit_derivative_f _).map e).ne_zero,(P.hasMap.2.map e).ne_zero⟩

theorem value_fraction (b : A) :
    ∃ (F : Polynomial (Polys m)) (n : ℕ), ∀ e : A →ₐ[ℂ] ℂ,
      e b = evaluate F (pair P e) / evaluate P.g (pair P e)^n := by
  obtain ⟨F,n,h⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x b
  refine ⟨F,n,fun e => (eq_div_iff (pow_ne_zero _ (good_pair P e).2.2)).mpr ?_⟩
  unfold pair
  rw [coordinates_evaluate,coordinates_evaluate,← h,map_mul,map_pow]

theorem pair_injective : Function.Injective (pair P) := by
  intro e e' he
  refine DFunLike.ext e e' fun b => ?_
  obtain ⟨F,n,h⟩ := value_fraction P b
  rw [h,h e',he]

theorem pair_realized (u : Fin m → ℂ) (z : ℂ)
    (hf : evaluate P.f (u,z) = 0) (hg : evaluate P.g (u,z) ≠ 0) :
    ∃ e : A →ₐ[ℂ] ℂ, pair P e = (u,z) := by
  letI : Algebra (Polys m) ℂ := (MvPolynomial.eval u).toAlgebra
  have H : P.P.HasMap z := by
    rw [StandardEtalePair.HasMap,aeval_def,aeval_def]
    exact ⟨hf,isUnit_iff_ne_zero.mpr hg⟩
  let v := (P.P.lift _ H).comp P.equivRing.toAlgHom
  have hb (b : ℂ) : v (algebraMap ℂ A b) = b := by
    rw [IsScalarTower.algebraMap_apply ℂ (Polys m) A,v.commutes]
    exact MvPolynomial.eval_C _
  let e : A →ₐ[ℂ] ℂ := { v.toRingHom with commutes' := hb }
  refine ⟨e,Prod.ext (funext fun i => ?_) ?_⟩
  · change v (algebraMap (Polys m) A (MvPolynomial.X i)) = u i
    rw [v.commutes]
    exact MvPolynomial.eval_X _
  · change v P.x = z
    simp [v]

theorem continuous_character_at {E : Type} [TopologicalSpace E] {f : E → A →ₐ[ℂ] ℂ}
    {x : E} : ContinuousAt f x ↔ ∀ b : A, ContinuousAt (fun z => f z b) x := by
  have h : IsInducing (fun e : A →ₐ[ℂ] ℂ => (⇑e : A → ℂ)) := ⟨rfl⟩
  exact h.continuousAt_iff.trans continuousAt_pi

include P in
theorem standard_coordinates (e : A →ₐ[ℂ] ℂ) :
    Nonempty (CoordinateChart (varTuple A m) e) := by
  classical
  let t := varTuple A m
  let u := coordinates t e
  obtain ⟨hp,hd,hq⟩ := good_pair P e
  obtain ⟨g,hg,hb,hr,hu⟩ := unique_root P.f P.g u (e P.x) hp hd hq
  let ok (v : Fin m → ℂ) := evaluate P.f (v,g v) = 0 ∧ evaluate P.g (v,g v) ≠ 0
  let f (v : Fin m → ℂ) := if h : ok v then
      (pair_realized P v (g v) h.1 h.2).choose else e
  have hpair : ∀ᶠ v in 𝓝 u, pair P (f v) = (v,g v) := by
    filter_upwards [hr] with v hv
    have H : ok v := hv
    simp only [f,dif_pos H]
    exact (pair_realized P v (g v) H.1 H.2).choose_spec
  have hcentre : f u = e := pair_injective P (hpair.self_of_nhds.trans (by rw [hb]))
  have hs : ∀ᶠ v in 𝓝 u, coordinates t (f v) = v :=
    hpair.mono fun _ hv => congrArg Prod.fst hv
  have ha : ∀ᶠ v in 𝓝 u, ∀ b : A, AnalyticAt ℂ (fun z => f z b) v := by
    filter_upwards [hg.eventually_analyticAt,eventually_eventually_nhds.mpr hpair,hr]
      with v hv he hn b
    obtain ⟨F,n,hF⟩ := value_fraction P b
    have h : AnalyticAt ℂ (fun z => (z,g z)) v := analyticAt_id.prod hv
    refine (((holomorphic_polynomial F _).comp h).div
      (((holomorphic_polynomial P.g _).comp h).pow n) (pow_ne_zero n hn.2)).congr ?_
    filter_upwards [he] with z hz
    simp only [Pi.div_apply,Pi.pow_apply,Function.comp_apply,hF,hz]
  have hc : ∀ᶠ v in 𝓝 u, ContinuousAt f v ∧ coordinates t (f v) = v :=
    (ha.and hs).mono fun _ hv => ⟨continuous_character_at.mpr fun b =>
      (hv.1 b).continuousAt,hv.2⟩
  have hc' : Continuous (pair P) := (coordinates_continuous t).prodMk (eval_continuous P.x)
  have he : ∀ᶠ w in 𝓝 (f u), f (coordinates t w) = w := by
    rw [hcentre]
    filter_upwards [((coordinates_continuous t).tendsto e).eventually hpair,
      (hc'.tendsto e).eventually hu] with w hw hw'
    apply pair_injective P
    exact hw.trans (Prod.ext rfl (hw' (good_pair P w).1).symm)
  obtain ⟨C,hC,_,hm⟩ := chart_of_inverse (coordinates_continuous t) hc he
  refine ⟨C,hm,?_,?_,?_⟩
  · rw [hC]; exact hcentre
  · rw [hC]; exact hs
  · rw [hC]; exact ha

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
