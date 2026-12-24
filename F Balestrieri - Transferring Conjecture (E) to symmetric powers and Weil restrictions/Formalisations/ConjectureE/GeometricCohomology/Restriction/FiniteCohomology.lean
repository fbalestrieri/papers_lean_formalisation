import ConjectureE.GeometricCohomology.Restriction.FiniteHomology

/-! # Finite presentations of cohomology in the vanishing-homology case -/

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

attribute [local instance high] Prod.instModule

section
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module ℤ M] [Module ℤ N] [Module ℤ P]

theorem finite_lifts (f : M →ₗ[ℤ] N) [Module.Finite ℤ N] (hf : Function.Surjective f) :
    ∃ T : Submodule ℤ M, T.FG ∧ Function.Surjective (f.domRestrict T) := by
  obtain ⟨n,s,hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.Finite.fg_top (R := ℤ) (M := N))
  choose t ht using fun i => hf (s i)
  refine ⟨_,Submodule.fg_span (Set.finite_range t),LinearMap.range_eq_top.mp ?_⟩
  rw [LinearMap.range_domRestrict,Submodule.map_span,← Set.range_comp,
    show f ∘ t = s from funext ht,hs]

theorem finite_detect (f : M →ₗ[ℤ] N) (q : M →ₗ[ℤ] P) [Module.Finite ℤ N]
    (hq : Function.Surjective q) (h : ∀ x, f x = 0 → q x = 0) : Module.Finite ℤ P := by
  let g := (LinearMap.ker f).liftQ q (fun x hx => h _ hx)
  apply Module.Finite.of_surjective (g.comp f.quotKerEquivRange.symm.toLinearMap)
  intro x
  obtain ⟨y,rfl⟩ := hq x
  exact ⟨f.quotKerEquivRange ((LinearMap.ker f).mkQ y),
    congrArg g (f.quotKerEquivRange.symm_apply_apply _)⟩

/-- A finite family of test vectors detects whether a form annihilating
the kernel factors through a map with finitely generated cokernel. -/
theorem finite_tests (f : M →ₗ[ℤ] N)
    [Module.Projective ℤ N] [Module.Finite ℤ (N ⧸ LinearMap.range f)] :
    ∃ T : Submodule ℤ M, T.FG ∧
      ∀ l : M →ₗ[ℤ] ℤ, (∀ x, f x = 0 → l x = 0) → (∀ x ∈ T, l x = 0) →
      ∃ g : N →ₗ[ℤ] ℤ, ∀ x, g (f x) = l x := by
  obtain ⟨U,hU,hu⟩ := finite_lifts (LinearMap.range f).mkQ
    (LinearMap.range f).mkQ_surjective
  haveI := Module.Finite.iff_fg.mpr hU
  let S := (LinearMap.range f) ⊓ U
  haveI : Module.Finite ℤ S := Module.Finite.iff_fg.mpr (hU.of_le inf_le_right)
  let W := Submodule.comap f S
  let p := (f.domRestrict W).codRestrict S (fun x => x.property)
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y,hy⟩ := x.property.1
    exact ⟨⟨y,show f y ∈ S by rw [hy]; exact x.property⟩,Subtype.ext hy⟩
  obtain ⟨V,hV,hv⟩ := finite_lifts p hp
  let a := f.coprod U.subtype
  have ha : Function.Surjective a := by
    intro x
    obtain ⟨y,hy⟩ := hu ((LinearMap.range f).mkQ x)
    have hxy : x - y.val ∈ LinearMap.range f := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (LinearMap.range f).mkQ (x-y.val) = 0
      rw [map_sub,sub_eq_zero]; exact hy.symm
    obtain ⟨z,hz⟩ := hxy
    exact ⟨(z,y),(congrArg (· + y.val) hz).trans (sub_add_cancel _ _)⟩
  obtain ⟨r,hr⟩ := a.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
  refine ⟨V.map W.subtype,hV.map _,?_⟩
  intro l hl ht
  have he (x : M) (hx : f x ∈ U) : l x = 0 := by
    let s : S := ⟨f x,⟨x,rfl⟩,hx⟩
    obtain ⟨y,hy⟩ := hv s
    have H : f y.val.val = f x := congrArg Subtype.val hy
    have e := hl (x-y.val.val) (by rw [map_sub,H,sub_self])
    rw [map_sub,sub_eq_zero] at e
    exact e.trans (ht _ ⟨_,y.property,rfl⟩)
  refine ⟨l.comp ((LinearMap.fst ℤ M U).comp r),fun x => ?_⟩
  have H : f (r (f x)).1 + (r (f x)).2.val = f x := DFunLike.congr_fun hr (f x)
  have h := he (x-(r (f x)).1) (by
    rw [map_sub,sub_eq_iff_eq_add'.mpr H.symm]
    exact (r (f x)).2.property)
  exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans h)).symm

end

theorem finite_cohomology [Module.Projective ℤ (C.X n)] [Module.Projective ℤ (C.X (n-1))]
    [Module.Finite ℤ (homology C n)] [Subsingleton (homology C (n+1))] :
    Module.Finite ℤ (H C ℤ (n+1)) := by
  haveI := submodule_free_projective (cycles C n)
  obtain ⟨T,hT,ht⟩ := finite_tests (boundaryInto C n)
  haveI := Module.Finite.iff_fg.mpr hT
  let f : cocycles C ℤ (n+1) →ₗ[ℤ] (T →ₗ[ℤ] ℤ) :=
    (LinearMap.lcomp ℤ ℤ T.subtype).domRestrict _
  refine finite_detect f (boundaries C ℤ _).mkQ (boundaries C ℤ _).mkQ_surjective ?_
  intro x hx
  have he (y : C.X (n+1)) (hy : boundaryInto C n y = 0) : x.val y = 0 := by
    let z : cycles C (n+1) := ⟨y,congrArg Subtype.val hy⟩
    obtain ⟨w,hw⟩ := (homCls_zero z).mp (Subsingleton.elim _ _)
    change (C.d (n+2) (n+1)).hom w = y at hw
    rw [← hw]
    exact DFunLike.congr_fun (show d C ℤ _ _ x.val = 0 from x.property) w
  obtain ⟨g,hg⟩ := ht x.val he (fun y hy => DFunLike.congr_fun hx ⟨y,hy⟩)
  obtain ⟨r,hr⟩ := cycle_retraction (C := C) (n := n)
  apply (cls_zero x).mpr
  refine ⟨g.comp r,LinearMap.ext fun y => ?_⟩
  change g (r (boundaryInto C n y).val) = x.val y
  rw [hr,hg]

end
end ConjectureE.GeometricCohomology.Lefschetz
