import ConjectureE.ComparisonTheory.IntegralFinite
import ConjectureE.GeometricCohomology.DeRham.Tangent
import ConjectureE.GeometricCohomology.Restriction.AnalyticFlag
import ConjectureE.GeometricCohomology.DeRham.Map
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Finiteness of singular cohomology with finite coefficients -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ComplexPoints

namespace ConjectureE.ComparisonTheory
open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.Cohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 760000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n r : ℕ}

open GeometricCohomology.Lefschetz GeometricCohomology.Jet.SingularAdic
attribute [local instance high] Submodule.module Submodule.Quotient.module

theorem killed_finite {M : Type} [AddCommGroup M] [inst : Module ℤ M] [Module.Finite ℤ M]
    (hn : 0 < n) (h : ∀ x : M, (n : ℤ) • x = 0) : Finite M := by
  cases Subsingleton.elim (AddCommGroup.toIntModule M) inst
  apply Module.finite_of_fg_torsion
  exact fun x => ⟨⟨(n : ℤ),mem_nonZeroDivisors_of_ne_zero (by positivity)⟩,h x⟩

variable (Z : TopCat.{0})

/-- The obstructions in degree three and the ambiguity in degree two
are both finite. This works even when integral classes do not surject. -/
theorem finite_modular [Module.Finite ℤ (Singular Z ℤ 2)]
    [Module.Finite ℤ (Singular Z ℤ 3)] (hn : 0 < n) :
    Finite (Singular Z (ZMod n) 2) := by
  haveI := singular_projective Z 2
  let T := Submodule.torsionBy ℤ (Singular Z ℤ 3) (n : ℤ)
  haveI : Finite T := killed_finite hn (fun t => Subtype.ext t.property)
  let f := (reduce Z n).toAddMonoidHom.toIntLinearMap
  haveI : Finite (LinearMap.range f) := by
    apply killed_finite hn
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    change (n : ℤ) • reduce Z n x = 0
    rw [← map_zsmul]
    exact (Integral.reduce_zero hn _).mpr ⟨x,rfl⟩
  have obs (x : Singular Z (ZMod n) 2) :
      ∃ (a : Cochain (chains Z) ℤ 2) (z : cocycles (chains Z) ℤ 3)
        (_h : d (chains Z) ℤ 2 3 a = (n : ℤ) • z.val)
        (e : d (chains Z) (ZMod n) 2 3 (reduceCochain n a) = 0),
        cls ⟨_,e⟩ = x := by
    obtain ⟨x,rfl⟩ := (boundaries _ _ _).mkQ_surjective x
    obtain ⟨a,ha⟩ := lift_cochain x.val
    have hc : reduceCochain n (d (chains Z) ℤ 2 3 a) = 0 := by
      rw [reduceCochain,← d_map]
      exact (congrArg (d (chains Z) (ZMod n) 2 3) ha).trans x.property
    obtain ⟨t,ht⟩ := divide_cochain hn.ne' hc
    have hz : d (chains Z) ℤ 3 4 t = 0 := by
      apply cancel_cochain hn.ne'
      rw [← map_smul,← ht,d_d]
    exact ⟨a,⟨t,hz⟩,ht,by rw [ha]; exact x.property,congrArg cls (Subtype.ext ha)⟩
  choose a z h e he using obs
  let β (x : Singular Z (ZMod n) 2) : T := ⟨cls (z x),by
    change (n : ℤ) • cls (z x) = 0
    rw [cls,← map_smul]
    exact (cls_zero _).mpr ⟨a x,h x⟩⟩
  have hr (x y : Singular Z (ZMod n) 2) (hxy : β x = β y) :
      x - y ∈ LinearMap.range f := by
    have hz : cls (z x - z y) = 0 := by
      rw [cls,map_sub,sub_eq_zero]
      exact congrArg Subtype.val hxy
    obtain ⟨w,hw⟩ := (cls_zero _).mp hz
    change Cochain (chains Z) ℤ 2 at w
    change d (chains Z) ℤ 2 3 w = (z x).val - (z y).val at hw
    have hd : d (chains Z) ℤ 2 3 (a x - a y - (n : ℤ) • w) = 0 := by
      rw [map_sub,map_sub,map_smul,h,h,hw,smul_sub,sub_self]
    refine ⟨cls ⟨_,hd⟩,?_⟩
    conv_rhs => rw [← he x,← he y,cls,cls,← map_sub]
    refine congrArg cls (Subtype.ext ?_)
    change reduceCochain n (a x - a y - (n : ℤ) • w) = reduceCochain n (a x) - reduceCochain n (a y)
    rw [map_sub,map_sub,map_smulₛₗ,map_natCast,ZMod.natCast_self,zero_smul,sub_zero]
  let g (t : Set.range β) := t.property.choose
  refine Finite.of_surjective (fun t : Set.range β × LinearMap.range f => t.2.val + g t.1) ?_
  intro x
  let t : Set.range β := ⟨β x,x,rfl⟩
  exact ⟨(t,⟨_,hr x (g t) t.property.choose_spec.symm⟩),sub_add_cancel _ _⟩

theorem finite_betti (hp : Variety p) (hn : 0 < n) :
    Finite (Singular (points p) (ZMod n) 2) := by
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton p
  obtain ⟨d,u⟩ := SmoothDimension.global_dimension p
  obtain ⟨r,j,hj,h⟩ := hp.projective
  haveI := compact j h
  haveI := hausdorff j h
  obtain ⟨a,_⟩ := smooth_atlas p d
  haveI := integral_finite (points p) a.contractible 1
  haveI := integral_finite (points p) a.contractible 2
  haveI := integral_finite (points p) a.contractible 3
  haveI := Integral.finite_singular (X := points p) (n := 1)
  haveI := Integral.finite_singular (X := points p) (n := 2)
  exact finite_modular (points p) hn

end
end ConjectureE.ComparisonTheory
