import ConjectureE.Hypersurface.CutFibres
import ConjectureE.GenericSmoothness.DifferentialSplitting

/-! # A relative coordinate defined by a function with a nonvanishing derivative -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped KaehlerDifferential TensorProduct
namespace ConjectureE.Hypersurface
open SmoothDimension KaehlerDifferential Polynomial TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {m : ℕ}

theorem line_standard (R : Type) [CommRing R] [Nontrivial R] :
    Algebra.IsStandardSmoothOfRelativeDimension 1 R R[X] := by
  let b := (Module.Basis.singleton Unit R[X]).map (polynomialEquiv R).symm
  haveI : Algebra.IsStandardSmooth R R[X] := by
    refine Algebra.IsStandardSmooth.of_basis_kaehlerDifferential b ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨X,by simp [b,polynomialEquiv_symm]⟩
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth,
    (polynomialEquiv R).rank_eq,Module.rank_self,Nat.cast_one]

theorem line_dimension (R : Type) [CommRing R] [Nontrivial R] :
    SmoothOfRelativeDimension 1 (sp (C : R →+* R[X])) :=
  standard_map (algebraMap R R[X]) (RingHom.isStandardSmoothOfRelativeDimension_algebraMap
    1 |>.mpr (line_standard R))

theorem split_coordinate [Algebra R A] [Algebra R[X] A] [IsScalarTower R R[X] A]
    (δ : Derivation R A A) (h : δ (algebraMap R[X] A X) = 1) :
    ∃ l, l ∘ₗ mapBaseChange R R[X] A = LinearMap.id := by
  let v : A ⊗[R[X]] Ω[R[X]⁄R] := 1 ⊗ₜ[R[X]] D R R[X] X
  let l := δ.liftKaehlerDifferential.smulRight v
  refine ⟨l,LinearMap.ext fun z => ?_⟩
  rw [LinearMap.comp_apply,LinearMap.id_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul a w =>
    obtain ⟨P,rfl⟩ := (polynomialEquiv R).symm.surjective w
    rw [polynomialEquiv_symm,← smul_tmul, mapBaseChange_tmul,KaehlerDifferential.map_D,
      map_smul]
    have H : l (D R A (algebraMap R[X] A X)) = v := by
      rw [show l = _ from rfl,LinearMap.smulRight_apply,Derivation.liftKaehlerDifferential_comp_D,
        h,one_smul]
    rw [H]
    dsimp only [v]
    rw [smul_tmul',smul_eq_mul,mul_one]

theorem graph_smooth [Algebra R A] [Algebra.Smooth R A] (f : A)
    (δ : Derivation R A A) (h : IsUnit (δ f)) :
    Smooth (sp (aeval (R := R) f).toRingHom) := by
  letI := (aeval (R := R) f).toRingHom.toAlgebra
  haveI : IsScalarTower R R[X] A :=
    IsScalarTower.of_algebraMap_eq fun r => ((aeval (R := R) f).commutes r).symm
  haveI : Algebra.FinitePresentation R[X] A :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R R[X] A
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp h
  haveI : Algebra.FormallySmooth R[X] A := by
    apply GenericSmoothness.smooth_of_split R
    apply split_coordinate (a • δ)
    change a * δ (aeval f X) = 1
    rw [aeval_X,mul_comm,ha]
  haveI : Algebra.Smooth R[X] A := ⟨inferInstance,inferInstance⟩
  rw [sp,HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr (inferInstanceAs (Algebra.Smooth R[X] A))

theorem graph_dimension {Z : Scheme.{0}} (g : Z ⟶ Spec (.of R[X])) [Smooth g]
    [Nontrivial R] (h : SmoothOfRelativeDimension (m+1) (g ≫ sp (C : R →+* R[X]))) :
    SmoothOfRelativeDimension m g := by
  haveI := line_dimension R
  apply source_local (@SmoothOfRelativeDimension m)
  intro x
  obtain ⟨V,i,n,hi,⟨y,hy⟩,hn⟩ := local_dimension g x
  have H := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (m+1)) h i
  rw [← Category.assoc] at H
  have he : n + 1 = m + 1 := dimension_unique _ y (smoothOfRelativeDimension_comp
    n 1 (i ≫ g) (sp (C : R →+* R[X]))) H
  have e := Nat.add_right_cancel he
  exact ⟨_,i,hi,⟨y,hy⟩,e ▸ hn⟩

theorem zero_square [Algebra R A] (f : A) :
    ∃ b, IsPullback b (zeroι f) (sp (evalRingHom (0 : R))) (sp (aeval (R := R) f).toRingHom) := by
  haveI : IsClosedImmersion (sp (evalRingHom (0 : R))) :=
    IsClosedImmersion.spec_of_surjective _ (fun x => ⟨C x,eval_C⟩)
  apply square_of_factors
  intro B b
  obtain ⟨g,rfl⟩ := sp_surjective b
  rw [factors_zero,sp_comp]
  constructor
  · intro h
    refine ⟨sp (g.comp (algebraMap R A)),?_⟩
    rw [sp_comp]
    congr 1
    apply Polynomial.ringHom_ext
    · intro r
      simp
    · simp [h]
  · rintro ⟨u,hu⟩
    obtain ⟨φ,rfl⟩ := sp_surjective u
    rw [sp_comp] at hu
    have H := DFunLike.congr_fun (sp_inj hu) X
    simpa using H.symm

theorem quotient_dimension [Algebra R A] [Nontrivial R] (f : A)
    (δ : Derivation R A A) (h : IsUnit (δ f))
    (hd : SmoothOfRelativeDimension (m+1) (sp (algebraMap R A))) :
    SmoothOfRelativeDimension m (zeroι f ≫ sp (algebraMap R A)) := by
  let g := sp (aeval (R := R) f).toRingHom
  let l := sp (C : R →+* R[X])
  have hg : g ≫ l = sp (algebraMap R A) := by
    rw [show g = _ from rfl,show l = _ from rfl,sp_comp]
    exact congrArg sp (aeval (R := R) f).comp_algebraMap
  haveI : Algebra.Smooth R A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom
      (algebraMap R A))).mp (SmoothOfRelativeDimension.smooth (m+1) _))
  haveI := graph_smooth f δ h
  have H := graph_dimension (m := m) g (by rw [hg]; exact hd)
  obtain ⟨b,sq⟩ := zero_square (R := R) f
  have he : sp (evalRingHom (0 : R)) ≫ l = 𝟙 _ := by
    rw [show l = _ from rfl,sp_comp]
    have e : (evalRingHom (0 : R)).comp C = RingHom.id _ := RingHom.ext fun _ => eval_C
    rw [e]
    exact Spec.map_id _
  have hb : b = zeroι f ≫ sp (algebraMap R A) := by
    rw [← hg,← Category.assoc,← sq.w,Category.assoc,he,Category.comp_id]
  rw [← hb]
  exact dimension_on_pullback sq.flip H

theorem extend_derivation [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [Algebra.FormallyEtale A B] (δ : Derivation R A A) :
    ∃ ε : Derivation R B B, ∀ x, ε (algebraMap A B x) = algebraMap A B (δ x) := by
  let l := (AlgebraTensorModule.rid A B B).toLinearMap ∘ₗ
    (δ.liftKaehlerDifferential.baseChange B) ∘ₗ
    (tensorKaehlerEquivOfFormallyEtale R A B).symm.toLinearMap
  refine ⟨l.compDer (D R B),fun x => ?_⟩
  change l (D R B (algebraMap A B x)) = _
  rw [show l = _ from rfl,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.baseChange_tmul,
    Derivation.liftKaehlerDifferential_comp_D,
    AlgebraTensorModule.rid_tmul,Algebra.smul_def,mul_one]

def Transverse (c : R →+* A) (f : A) (x : Spec (.of A)) : Prop :=
  letI := c.toAlgebra
  ∃ δ : Derivation R A A, δ f ∉ x.asIdeal

theorem transverse_local {c : R →+* A} {f : A} {x : Spec (.of A)}
    (h : Transverse c f x) (hd : SmoothOfRelativeDimension (m+1) (sp c)) :
    ∃ (B : CommRingCat.{0}) (g : A →+* B), IsOpenImmersion (sp g) ∧ x ∈ Set.range (sp g) ∧
      SmoothOfRelativeDimension m (zeroι (g f) ≫ sp (g.comp c)) := by
  letI := c.toAlgebra
  obtain ⟨δ,hδ⟩ := h
  let B := Localization.Away (δ f)
  let g := algebraMap A B
  haveI : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (δ f))
  haveI : Nontrivial R := @RingHom.domain_nontrivial _ _ _ _ c (PrimeSpectrum.nontrivial x)
  obtain ⟨ε,he⟩ := extend_derivation (B := B) δ
  refine ⟨.of B,g,inferInstance,?_,?_⟩
  · have H := PrimeSpectrum.localization_away_comap_range B (δ f)
    exact (eq_iff_iff.mp congr(x ∈ $H)).mpr hδ
  · have H := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (m+1)) hd (sp g)
    rw [sp_comp] at H
    have hu : IsUnit (ε (g f)) := by
      rw [show g = algebraMap A B from rfl,he]
      exact IsLocalization.Away.algebraMap_isUnit _
    have eq : g.comp c = algebraMap R B := (IsScalarTower.algebraMap_eq R A B).symm
    rw [eq] at H ⊢
    exact quotient_dimension _ ε hu H

end
end ConjectureE.Hypersurface
