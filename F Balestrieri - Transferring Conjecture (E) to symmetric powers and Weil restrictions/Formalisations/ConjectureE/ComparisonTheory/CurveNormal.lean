import ConjectureE.ComparisonTheory.CurveAffineTwo
import ConjectureE.ComparisonTheory.CurveUniformizer
import ConjectureE.CurveMap.NormalCurveCompletion

/-! # A normal algebraic curve over the complex numbers is smooth -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

open AlgebraicGeometry CategoryTheory.Limits ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T U V W : Scheme.{0}} {p : X ⟶ Spec CField}
    {q : Y ⟶ Spec CField} {m n : ℕ}

open CurveMap
variable {A : Type} [CommRing A] [Algebra ℂ A]

omit [Algebra ℂ A] in
theorem dedekind [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (hd : ringKrullDim A = 1) : IsDedekindDomain A := by
  have h : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (by rw [hd,Nat.cast_one])
  haveI : Ring.DimensionLEOne A := by
    constructor
    intro J hn hI
    rcases Ring.krullDimLE_one_iff.mp h J hI with hp|hp
    · exact False.elim (hn (bot_unique (hp.2 ⟨inferInstance,bot_le⟩ bot_le)))
    exact hp
  exact (isDedekindDomain_iff A (FractionRing A)).mpr
    ⟨inferInstance,inferInstance,inferInstance,
      fun {_} => (isIntegrallyClosed_iff (FractionRing A)).mp inferInstance⟩

theorem etale_point [IsDomain A] [Algebra.FiniteType ℂ A] [IsIntegrallyClosed A]
    (hd : ringKrullDim A = 1) (x : A →ₐ[ℂ] ℂ) :
    ∃ (B : CommRingCat.{0}) (b : A →+* B) (t : B) (y : B →+* ℂ),
      IsOpenImmersion (sp b) ∧ y.comp b = x.toRingHom ∧ y t = 0 ∧
        Etale (sp (Polynomial.eval₂RingHom (b.comp (algebraMap ℂ A)) t)) := by
  haveI := Algebra.FiniteType.isNoetherianRing ℂ A
  haveI := dedekind hd
  let q := RingHom.ker x.toRingHom
  haveI : q.IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (show Function.Surjective x.toRingHom from fun z => ⟨algebraMap ℂ A z,x.commutes _⟩)
  have hn : q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (fun hf => zero_ne_one ((ringKrullDim_eq_zero_of_isField hf).symm.trans hd))
  obtain ⟨f,t,hf,ht,he⟩ := etale_parameter x q rfl hn
  let B := Localization.Away f
  let b := algebraMap A B
  have hu : IsUnit (x.toRingHom f) := isUnit_iff_ne_zero.mpr hf
  let y : B →+* ℂ := IsLocalization.Away.lift _ hu
  refine ⟨.of B,b,b t,y,IsOpenImmersion.of_isLocalization f,IsLocalization.Away.lift_comp f hu,
    (IsLocalization.Away.lift_eq _ hu _).trans ht,?_⟩
  have hu : Polynomial.eval₂RingHom (b.comp (algebraMap ℂ A)) (b t) =
      b.comp (Polynomial.aeval (R := ℂ) t).toRingHom := by ext <;> simp
  rw [hu,← sp_comp]
  exact he

theorem normal_parameter [AlgebraicGeometry.IsIntegral X] (p : X ⟶ Spec CField)
    [LocallyOfFiniteType p] (hd : topologicalKrullDim X = 1) (hn : NormalStalks X)
    (x : Pt p) :
    ∃ (B : CommRingCat.{0}) (a : Spec B ⟶ X) (c : ℂ →+* B) (t : B) (y : B →+* ℂ),
      IsOpenImmersion a ∧ a ≫ p = sp c ∧ morphism x = sp y ≫ a ∧ y t = 0 ∧
        Etale (sp (Polynomial.eval₂RingHom c t)) := by
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show support x ∈ (⊤ : X.Opens) from trivial)
  haveI : Nonempty V := ⟨support x,hx⟩
  let A := Γ(X,V)
  let i := hV.fromSpec
  obtain ⟨c,hc⟩ := sp_surjective (i ≫ p)
  letI : Algebra ℂ A := c.toAlgebra
  haveI : LocallyOfFiniteType (sp c) := by rw [hc]; infer_instance
  haveI : Algebra.FiniteType ℂ A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom c)).mp inferInstance)
  haveI := hn.affine V hV
  have hx' : support x ∈ Set.range i := by unfold i; rw [hV.range_fromSpec];exact hx
  obtain ⟨ξ,he⟩ := point_morphism (A := A) i hc.symm x hx'
  haveI : Nonempty (Spec A) := ⟨sp ξ.toRingHom (IsLocalRing.closedPoint ℂ)⟩
  haveI := isIntegral_of_isOpenImmersion i
  have hdim : ringKrullDim A = 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (dim_open i p).trans hd
  obtain ⟨B,b,t,y,hb,hy,ht,h⟩ := etale_point hdim ξ
  refine ⟨B,sp b ≫ i,b.comp c,t,y,inferInstance,?_,?_,ht,h⟩
  · rw [Category.assoc,← hc,sp_comp]
  rw [← Category.assoc,sp_comp,hy]
  exact congrArg morphism he.symm

theorem normal_smooth [AlgebraicGeometry.IsIntegral X] (p : X ⟶ Spec CField)
    [LocallyOfFiniteType p] (hd : topologicalKrullDim X = 1) (hn : NormalStalks X) :
    Smooth p := by
  apply SmoothDimension.source_local
  intro z
  obtain ⟨x,hx,hz⟩ := Jet.point_in p (isClosed_closure (s := {z})).isLocallyClosed
    ⟨z,subset_closure (Set.mem_singleton _)⟩
  obtain ⟨B,a,c,t,y,ha,hc,he,_,h⟩ := normal_parameter p hd hn ⟨x,hx⟩
  refine ⟨Spec B,a,ha,?_,?_⟩
  · have hs : support (p := p) ⟨x,hx⟩ ∈ Set.range a := by
      unfold support
      rw [he]
      exact ⟨_,rfl⟩
    exact (specializes_iff_mem_closure.mpr hz).mem_open a.isOpenEmbedding.isOpen_range hs
  rw [hc]
  have hcomp : sp (Polynomial.eval₂RingHom c t) ≫ lineMap = sp c := by
    rw [lineMap,sp_comp]
    exact congrArg sp (by ext; simp)
  haveI : Smooth lineMap := line_smooth
  rw [← hcomp]
  infer_instance

theorem normal_dimension [AlgebraicGeometry.IsIntegral X] (p : X ⟶ Spec CField)
    [LocallyOfFiniteType p] (hd : topologicalKrullDim X = 1) (hn : NormalStalks X) :
    SmoothOfRelativeDimension 1 p := by
  haveI := normal_smooth p hd hn
  obtain ⟨m,hm⟩ := SmoothDimension.global_dimension p
  have h : m = 1 := by exact_mod_cast (SmoothDimension.field_dimension (n := m) p).symm.trans hd
  rwa [← h]

end
end ConjectureE.ComparisonTheory.Curve
