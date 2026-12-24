import ConjectureE.SheafLift.LineConstants
import ConjectureE.NormalOpen.NormalAction

/-! # Lifting sections to a normal chart -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal NormalOpen
open scoped TensorProduct nonZeroDivisors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

theorem algebraic_point {R B Ω : Type} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.Etale R B] [Module.FaithfullyFlat R B]
    [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] :
    Nonempty (B →ₐ[R] Ω) := by
  let T := Ω ⊗[R] B
  haveI : Module.Finite Ω T := Module.Finite.of_quasiFinite
  obtain ⟨I,hI⟩ := Ideal.exists_maximal T
  haveI : Field (T ⧸ I) := Ideal.Quotient.field I
  let f : T ⧸ I →ₐ[Ω] Ω := IsAlgClosed.lift (R := Ω) (S := T ⧸ I)
  exact ⟨((f.comp (Ideal.Quotient.mkₐ Ω I)).restrictScalars R).comp
    Algebra.TensorProduct.includeRight⟩

theorem affine_top {R : Type} [CommRing R] {M N : Ab (space R)} (φ : M ⟶ N) [Epi φ]
    (a : integers (space R) ⟶ N) :
    ∃ (B : CommRingCat.{0}) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.FaithfullyFlat R B) (x : Sec M (test R B)), atTest φ _ x = value a _ := by
  obtain ⟨B,c,e,c',t,_,ff,x,hx⟩ := affine_lift φ (value a (test R R))
  have eq : c = c' := by
    apply Algebra.algebra_ext
    intro x
    exact @IsScalarTower.algebraMap_apply R R B _ _ _ _ c' c t x
  subst c'
  exact ⟨B,c,e,ff,x,hx.trans (res_value a _)⟩

variable {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    (F Ω : Type) [Field F] [Algebra R F] [IsFractionRing R F]
    [Field Ω] [Algebra F Ω] [Algebra R Ω] [IsScalarTower R F Ω]
    [IsAlgClosed Ω] [IsGalois F Ω]

omit [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [IsFractionRing R F] in
theorem finite_point {B : Type} [CommRing B] [Algebra R B] [Algebra.Etale R B]
    [Module.FaithfullyFlat R B] :
    ∃ L : FiniteGaloisIntermediateField F Ω, Nonempty (B →ₐ[R] L) := by
  obtain ⟨f⟩ := algebraic_point (R := R) (B := B) (Ω := Ω)
  obtain ⟨s,hs,h⟩ := subalgebra_generators f
  haveI := hs.to_subtype
  let L := FiniteGaloisIntermediateField.adjoin F s
  let T := L.toIntermediateField
  let g : B →ₐ[R] T := (f.codRestrict (T.toSubalgebra.restrictScalars R)
    (h _ (FiniteGaloisIntermediateField.subset_adjoin F s)))
  exact ⟨L,⟨g⟩⟩

abbrev Test (L : Type) [Field L] [Algebra R L] (r : R) [Algebra.Etale R (chart L r)] :=
  test R (chart L r)

theorem chart_lift (a : integers (space R) ⟶ two (gm R)) :
    ∃ (L : FiniteGaloisIntermediateField F Ω) (r : R), r ≠ 0 ∧
      ∃ (_ : Algebra.Etale R (chart L r)), Lifts (gm R) (value a (Test L r)) := by
  obtain ⟨B,_,_,_,x,hx⟩ := affine_top (last (gm R)) a
  obtain ⟨L,f⟩ := finite_point F Ω (R := R) (B := B)
  obtain ⟨r,hr,h⟩ := prepare_map (F := F) f.some ∅ Set.finite_empty
  obtain ⟨et,_,g,_⟩ := h r hr (dvd_refl _)
  exact ⟨L,r,hr,et,res _ (arrow g) x,by rw [natural,hx,res_value]⟩

variable {F Ω} {L : Type} [Field L] [Algebra R L] [Algebra F L] [IsScalarTower R F L]
    [FiniteDimensional F L] [IsGalois F L] {r : R} [Algebra.Etale R (chart L r)]

abbrev onChart (r : R) [Algebra.Etale R (chart L r)] (g : Gal(L/F)) :
    Test L r ⟶ Test L r := arrow (act r g)

omit [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] [IsFractionRing R F]
    [FiniteDimensional F L] [IsGalois F L] in
theorem onChart_mul (g h : Gal(L/F)) :
    onChart r (g*h) = onChart r g ≫ onChart r h := by
  rw [onChart,onChart,onChart,arrow_comp,act_mul]

include F in
theorem lift_several (hr : r ≠ 0) {I : Type} [Finite I]
    (x : I → Sec (nextObj (gm R)) (Test L r)) :
    ∃ (s : R) (_ : s ≠ 0) (h : r ∣ s) (_ : Algebra.Etale R (chart L s)),
      ∀ i, ∃ y : Sec (mid (gm R)) (Test L s),
        atTest (proj (gm R)) _ y = res _
          (arrow (refineMap (AlgHom.id F L) h)) (x i) := by
  classical
  letI := Fintype.ofFinite I
  haveI := chart_algebraic (F := F) L r
  choose b hb hb' using fun i => generic_lift (x i)
  choose d hd div using fun i =>
    (Algebra.IsAlgebraic.isAlgebraic (R := R) (b i)).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero (hb i))
  obtain ⟨a,ha,ha'⟩ := prepare (R := R) F L ∅ Set.finite_empty
  let s := a * (r * ∏ i, d i)
  have hn : s ≠ 0 := mul_ne_zero ha (mul_ne_zero hr <| Finset.prod_ne_zero_iff.mpr (fun i _ => hd i))
  have hs : r ∣ s := (dvd_mul_right r _).trans (dvd_mul_left _ _)
  letI := (ha' s hn (dvd_mul_right _ _)).1
  let f := refineMap (AlgHom.id F L) hs
  letI : Algebra (chart L r) (chart L s) := f.toRingHom.toAlgebra
  haveI : IsScalarTower R (chart L r) (chart L s) := IsScalarTower.of_algebraMap_eq'
    f.comp_algebraMap.symm
  haveI := faithful (R := R) F L
  refine ⟨s,hn,hs,inferInstance,fun i => hb' i (chart L s) ?_⟩
  apply isUnit_of_dvd_unit (map_dvd f (div i))
  rw [f.commutes]
  have hi : d i ∣ s := (Finset.dvd_prod_of_mem d (Finset.mem_univ i)).trans
    ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  exact isUnit_of_dvd_unit (map_dvd _ hi) (NormalOpen.unit L s hn)

theorem chart_defect (F Ω : Type) [Field F] [Algebra R F] [IsFractionRing R F]
    [Field Ω] [Algebra F Ω] [Algebra R Ω] [IsScalarTower R F Ω]
    [IsAlgClosed Ω] [IsGalois F Ω] (a : integers (space R) ⟶ two (gm R)) :
    ∃ (L : FiniteGaloisIntermediateField F Ω) (r : R), r ≠ 0 ∧
      ∃ (_ : Algebra.Etale R (chart L r)) (c : Gal(L/F) → Gal(L/F) → Sec (gm R) (Test L r)),
        HasDefect (gm R) (onChart r) (value a (Test L r)) c := by
  obtain ⟨L,r,hr,_,y,hy⟩ := chart_lift F Ω a
  choose x hx using fun g : Gal(L/F) => exact_at (nextObj (gm R)) (Test L r)
    (res (one (gm R)) (onChart r g) y - y) (by
      rw [map_sub,natural]
      change res (two (gm R)) _ (atTest (last (gm R)) _ y) - atTest (last (gm R)) _ y = 0
      rw [hy,res_value,sub_self])
  obtain ⟨s,hs,h,_,l⟩ := lift_several (F := F) hr x
  let f := arrow (refineMap (AlgHom.id F L) h)
  refine ⟨L,s,hs,inferInstance,has_defect onChart_mul (res _ f y) (by rw [natural,hy,res_value]) ?_⟩
  intro g
  obtain ⟨b,hb⟩ := l g
  have he : f ≫ onChart r g = onChart s g ≫ f := by
    unfold f
    rw [onChart,onChart,arrow_comp,arrow_comp,
      act_comm _ h g g (fun _ => rfl)]
  refine ⟨b,?_⟩
  change atTest (proj (gm R)) _ b = res _ f (x g) at hb
  rw [step_apply,hb,natural,hx,map_sub,res_comp,res_comp,he]

end
end ConjectureE.SheafLift
