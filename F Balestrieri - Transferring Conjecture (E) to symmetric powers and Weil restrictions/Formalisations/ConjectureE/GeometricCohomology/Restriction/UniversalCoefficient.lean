import Mathlib.Algebra.EuclideanDomain.Int
import ConjectureE.GeometricCohomology.Restriction.IntegralHomology
import ConjectureE.GeometricCohomology.Restriction.FreeBoundaries

/-! # The universal coefficient map for integral chain complexes -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

section Split

variable {R A B E : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]
    [Module R A] [Module R B] [Module R E]

/-- A retraction onto the kernel when the image is projective. -/
theorem retract_kernel (f : A →ₗ[R] B) [Module.Projective R (LinearMap.range f)] :
    ∃ r : A →ₗ[R] LinearMap.ker f, ∀ x : LinearMap.ker f, r x.val = x := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict f)
  let r := LinearMap.id - s.comp f.rangeRestrict
  have hr (x : A) : r x ∈ LinearMap.ker f := by
    have H : f (s (f.rangeRestrict x)) = f x :=
      congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict x))
    change f (x - s (f.rangeRestrict x)) = 0
    rw [map_sub,H,sub_self]
  refine ⟨r.codRestrict _ hr,fun x => Subtype.ext ?_⟩
  change x.val - s (f.rangeRestrict x.val) = x.val
  rw [show f.rangeRestrict x.val = 0 from Subtype.ext x.property,map_zero,sub_zero]

/-- Extend across a submodule when the quotient is projective. -/
theorem extend_submodule (S : Submodule R A) [Module.Projective R (A ⧸ S)] (t : S →ₗ[R] E) :
    ∃ r : A →ₗ[R] E, ∀ x : S, r x.val = t x := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property S.mkQ LinearMap.id S.mkQ_surjective
  let r := LinearMap.id - s.comp S.mkQ
  have hr (x : A) : r x ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ (x - s (S.mkQ x)) = 0
    rw [map_sub,show S.mkQ (s (S.mkQ x)) = S.mkQ x from DFunLike.congr_fun hs _,sub_self]
  refine ⟨t.comp (r.codRestrict _ hr),fun x => congrArg t (Subtype.ext ?_)⟩
  change x.val - s (S.mkQ x.val) = x.val
  rw [show S.mkQ x.val = 0 from (Submodule.Quotient.mk_eq_zero S).mpr x.property,map_zero,sub_zero]

theorem factor_range (f : A →ₗ[R] B) (t : A →ₗ[R] E)
    (ht : LinearMap.ker f ≤ LinearMap.ker t) :
    ∃ r : LinearMap.range f →ₗ[R] E, ∀ x : A, r (f.rangeRestrict x) = t x := by
  let b := f.quotKerEquivRange
  refine ⟨((LinearMap.ker f).liftQ t ht).comp b.symm.toLinearMap,fun x => ?_⟩
  have H : f.rangeRestrict x = b (Submodule.Quotient.mk x) := rfl
  rw [H,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

end Split

theorem cycle_retraction [Module.Projective ℤ (C.X (n-1))] :
    ∃ r : C.X n →ₗ[ℤ] cycles C n, ∀ z : cycles C n, r z.val = z := by
  haveI := submodule_free_projective (LinearMap.range (C.d n (n-1)).hom)
  exact retract_kernel _

theorem universal_surjective [Module.Projective ℤ (C.X (n-1))] :
    Function.Surjective (universal C K n) := by
  obtain ⟨r,hr⟩ := cycle_retraction (C := C) (n := n)
  intro x
  let t := (x.comp (homCls C n)).comp r
  have ht : d C K n (n+1) t = 0 := by
    apply LinearMap.ext
    intro z
    change x (homCls C n (r (boundaryInto C n z).val)) = 0
    rw [hr,(homCls_zero _).mpr ⟨z,rfl⟩,map_zero]
  refine ⟨cls ⟨t,ht⟩,LinearMap.ext fun z => ?_⟩
  obtain ⟨v,rfl⟩ := (LinearMap.range (boundaryInto C n)).mkQ_surjective z
  change x (homCls C n (r v.val)) = x (homCls C n v)
  rw [hr]

theorem universal_injective [Module.Projective ℤ (C.X (n-1))]
    [Module.Projective ℤ (homology C n)] :
    Function.Injective (universal C K (n+1)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨t,rfl⟩ := (boundaries C K (n+1)).mkQ_surjective x
  have ht : LinearMap.ker (boundaryInto C n) ≤ LinearMap.ker t.val := by
    intro y hy
    have hz : (C.d (n+1) n).hom y = 0 :=
      congrArg Subtype.val (show boundaryInto C n y = 0 from hy)
    let z : cycles C (n+1) := ⟨y,hz⟩
    exact DFunLike.congr_fun hx (homCls C (n+1) z)
  obtain ⟨r,hr⟩ := factor_range _ _ ht
  obtain ⟨s,hs⟩ := extend_submodule (LinearMap.range (boundaryInto C n)) r
  obtain ⟨q,hq⟩ := cycle_retraction (C := C) (n := n)
  apply (cls_zero t).mpr
  refine ⟨s.comp q,LinearMap.ext fun y => ?_⟩
  change s (q (boundaryInto C n y).val) = t.val y
  rw [hq]
  exact (hs ((boundaryInto C n).rangeRestrict y)).trans (hr y)

end
end ConjectureE.GeometricCohomology.Lefschetz
