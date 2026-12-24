import ConjectureE.GeometricCohomology.Jets.AnalyticFactors
import ConjectureE.GeometricCohomology.Jets.PrimitiveCharacters

/-! # Clopen subsets of the complex points of a finite domain -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter Polynomial
namespace Analytification.Connected

variable {m n d r : ℕ}

open scoped ConjectureE.GeometricCohomology.Jet.Analytification

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]

namespace Primitive
variable [Algebra (PolyVec n) A] [IsScalarTower ℂ (PolyVec n) A]
    [Module.IsTorsionFree (PolyVec n) A] (T : Primitive (PolyVec n) A ℂ)

def locus (T : Primitive (PolyVec n) A ℂ) : Set (Vec n × ℂ) :=
  {z | MvPolynomial.eval z.1 T.d ≠ 0 ∧ evaluate T.P z = 0}

def atRoot (z : T.locus) : A →ₐ[ℂ] ℂ where
  toRingHom := T.lift (MvPolynomial.eval z.val.1) z.val.2 z.property.1 z.property.2
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply ℂ (PolyVec n) A]
    exact (T.lift_base _ _ z.property.1 z.property.2 _).trans (MvPolynomial.eval_C c)

theorem atRoot_eval (z : T.locus) (a : A) :
    T.atRoot z a = evaluate (T.numerator a) z.val / MvPolynomial.eval z.val.1 T.d := rfl

theorem atRoot_continuous : Continuous T.atRoot := by
  apply continuous_character.mpr
  intro a
  simp only [atRoot_eval]
  have h : Continuous (evaluate (T.numerator a)) :=
    continuous_iff_continuousAt.mpr fun x => (holomorphic_polynomial _ x).continuousAt
  have hd : Continuous (fun x => MvPolynomial.eval x T.d) :=
    continuous_iff_continuousAt.mpr fun x => (holomorphic_eval _ x).continuousAt
  exact (h.comp continuous_subtype_val).div
    (hd.comp (continuous_fst.comp continuous_subtype_val)) (fun z => z.property.1)

def coord (_T : Primitive (PolyVec n) A ℂ) (e : A →ₐ[ℂ] ℂ) : Vec n :=
  fun i => e (algebraMap (PolyVec n) A (MvPolynomial.X i))

omit [IsDomain A] [Module.IsTorsionFree (PolyVec n) A] in
theorem coord_eq (e : A →ₐ[ℂ] ℂ) :
    MvPolynomial.eval (T.coord e) = e.toRingHom.comp (algebraMap (PolyVec n) A) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [MvPolynomial.eval_C,RingHom.comp_apply]
    have he := e.commutes c
    rw [IsScalarTower.algebraMap_apply ℂ (PolyVec n) A] at he
    exact he.symm
  · intro i
    rw [MvPolynomial.eval_X]
    rfl

def pick (U : Set (A →ₐ[ℂ] ℂ)) : Set (Vec n × ℂ) :=
  Subtype.val '' (T.atRoot ⁻¹' U)

theorem mem_pick {U : Set (A →ₐ[ℂ] ℂ)} (z : T.locus) :
    z.val ∈ T.pick U ↔ T.atRoot z ∈ U := by
  refine ⟨?_,fun h => ⟨z,h,rfl⟩⟩
  rintro ⟨u,hu,he⟩
  exact Subtype.val_injective he ▸ hu

theorem locally_selected {U : Set (A →ₐ[ℂ] ℂ)} (hU : IsClopen U)
    (x : Vec n) (hx : MvPolynomial.eval x T.d ≠ 0) : LocalSelection T.P (T.pick U) x := by
  intro z hz
  let a : T.locus := ⟨(x,z),hx,(mem_branches T.monic).mp hz⟩
  have H := hU.preimage T.atRoot_continuous
  have h : ∀ᶠ u in 𝓝 a, u.val ∈ T.pick U ↔ a.val ∈ T.pick U := by
    simp only [mem_pick]
    by_cases ha : T.atRoot a ∈ U
    · exact (H.isOpen.eventually_mem ha).mono fun _ hm => iff_of_true hm ha
    · exact (H.isClosed.isOpen_compl.eventually_mem (show a ∈ (T.atRoot ⁻¹' U)ᶜ from ha)).mono
        fun _ hm => iff_of_false hm ha
  have hd : Tendsto (fun u : Vec n × ℂ => MvPolynomial.eval u.1 T.d)
      (𝓝 (x,z)) (𝓝 (MvPolynomial.eval x T.d)) :=
    (holomorphic_eval T.d x).continuousAt.tendsto.comp continuousAt_fst
  have h' := (eventually_nhds_subtype_iff T.locus a
    (fun u => u ∈ T.pick U ↔ a.val ∈ T.pick U)).mp h
  filter_upwards [hd.eventually_ne hx,eventually_nhdsWithin_iff.mp h'] with u hu heu
  exact fun hr => heu ⟨hu,hr⟩

omit [IsDomain A] [Module.IsTorsionFree (PolyVec n) A] in
theorem coordinate_root (e : A →ₐ[ℂ] ℂ) : evaluate T.P (T.coord e,e T.y) = 0 := by
  unfold evaluate
  rw [T.coord_eq]
  exact T.root e.toRingHom

theorem coordinate_pick (U : Set (A →ₐ[ℂ] ℂ)) (e : A →ₐ[ℂ] ℂ)
    (he : e (algebraMap (PolyVec n) A T.d) ≠ 0) :
    (T.coord e,e T.y) ∈ T.pick U ↔ e ∈ U := by
  let a : T.locus := ⟨(T.coord e,e T.y),by rw [T.coord_eq]; exact he,T.coordinate_root e⟩
  have ha : T.atRoot a = e := by
    ext z
    rw [atRoot_eval]
    change eval₂ (MvPolynomial.eval (T.coord e)) (e T.y) (T.numerator z) /
      MvPolynomial.eval (T.coord e) T.d = e z
    rw [T.coord_eq]
    exact T.formula e.toRingHom he z
  exact (T.mem_pick a).trans (by rw [ha])

theorem clopen_constant {U : Set (A →ₐ[ℂ] ℂ)} (hU : IsClopen U)
    (e f : A →ₐ[ℂ] ℂ) (he : e (algebraMap (PolyVec n) A T.d) ≠ 0)
    (hf : f (algebraMap (PolyVec n) A T.d) ≠ 0) (h : e ∈ U) : f ∈ U := by
  refine (T.coordinate_pick U f hf).mp ?_
  exact selected_all T.monic T.prime (fun x => T.sep (MvPolynomial.eval x))
    (T.locally_selected hU) (by rw [T.coord_eq]; exact he) (T.coordinate_root e)
    ((T.coordinate_pick U e he).mpr h) _ (by rw [T.coord_eq]; exact hf)
    _ (T.coordinate_root f)

end Primitive

theorem affine_core (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A]
    [Algebra.FiniteType ℂ A] :
    ∃ a : A, a ≠ 0 ∧ ∀ (U : Set (A →ₐ[ℂ] ℂ)), IsClopen U →
      ∀ e f : A →ₐ[ℂ] ℂ, e a ≠ 0 → f a ≠ 0 → e ∈ U → f ∈ U := by
  obtain ⟨n,g,hg,fg⟩ := exists_finite_inj_algHom_of_fg ℂ A
  letI : Algebra (PolyVec n) A := g.toAlgebra
  haveI : FaithfulSMul (PolyVec n) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  haveI : IsScalarTower ℂ (PolyVec n) A := IsScalarTower.of_algebraMap_eq fun z =>
    (g.commutes z).symm
  haveI : Module.Finite (PolyVec n) A := fg
  obtain ⟨T⟩ := Primitive.exists_generator (PolyVec n) A ℂ
  exact ⟨_,(map_ne_zero_iff _ hg).mpr T.ne,fun _ => T.clopen_constant⟩

end Analytification.Connected

end
end ConjectureE.GeometricCohomology.Jet
