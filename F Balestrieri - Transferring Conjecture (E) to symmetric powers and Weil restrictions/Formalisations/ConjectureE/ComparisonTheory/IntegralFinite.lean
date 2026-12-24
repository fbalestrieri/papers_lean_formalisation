import ConjectureE.GeometricCohomology.Restriction.IntegralVanishing

/-! # Finiteness and reduction of integral singular cohomology without a first homology hypothesis -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

namespace SingularAdic

open CategoryTheory Module Lefschetz Node Node.Cohomology
attribute [local instance high] Submodule.module Submodule.Quotient.module

abbrev reduce (X : TopCat.{0}) (n : ℕ) :=
  change (chains X) (Int.castRingHom (ZMod n)) 2

namespace Integral

variable {X : TopCat.{0}} {n : ℕ}

attribute [local instance high] Prod.instModule

variable {C : ChainComplex (ModuleCat.{0} ℤ) ℕ}

/-- Evaluation on homology, together with a finite collection of tests
for the extension problem, detects integral cohomology. -/
theorem finite_cohomology [Module.Projective ℤ (C.X n)] [Module.Projective ℤ (C.X (n-1))]
    [Module.Finite ℤ (homology C n)] [Module.Finite ℤ (homology C (n+1))] :
    Module.Finite ℤ (H C ℤ (n+1)) := by
  haveI := submodule_free_projective (cycles C n)
  obtain ⟨T,hT,ht⟩ := finite_tests (boundaryInto C n)
  haveI := Module.Finite.iff_fg.mpr hT
  let f : cocycles C ℤ (n+1) →ₗ[ℤ] (T →ₗ[ℤ] ℤ) :=
    (LinearMap.lcomp ℤ ℤ T.subtype).domRestrict _
  let g := (Lefschetz.universal C ℤ (n+1)).comp (boundaries C ℤ (n+1)).mkQ
  refine finite_detect (f.prod g) (boundaries C ℤ _).mkQ (boundaries C ℤ _).mkQ_surjective ?_
  intro x hx
  have hf : f x = 0 := congrArg Prod.fst hx
  have hg : Lefschetz.universal C ℤ (n+1) (cls x) = 0 := congrArg Prod.snd hx
  have he (y : C.X (n+1)) (hy : boundaryInto C n y = 0) : x.val y = 0 := by
    let z : cycles C (n+1) := ⟨y,congrArg Subtype.val hy⟩
    exact DFunLike.congr_fun hg (homCls C (n+1) z)
  obtain ⟨w,hw⟩ := ht x.val he (fun y hy => DFunLike.congr_fun hf ⟨y,hy⟩)
  obtain ⟨r,hr⟩ := cycle_retraction (C := C) (n := n)
  apply (cls_zero x).mpr
  refine ⟨w.comp r,LinearMap.ext fun y => ?_⟩
  change w (r (boundaryInto C n y).val) = x.val y
  rw [hr,hw]

theorem finite_singular [Module.Finite ℤ (integral X n)]
    [Module.Finite ℤ (integral X (n+1))] : Module.Finite ℤ (Singular X ℤ (n+1)) := by
  haveI := singular_projective X n
  haveI := singular_projective X (n-1)
  exact finite_cohomology

theorem kernel [Module.Projective ℤ (C.X n)] {p : ℕ} (hp : 0 < p) (u : H C ℤ (n+1)) :
    change C (Int.castRingHom (ZMod p)) (n+1) u = 0 ↔
      ∃ v, (p : ℤ) • v = u := by
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := (boundaries _ _ _).mkQ_surjective u
    have hd : d C ℤ _ _ x.val = 0 := x.property
    obtain ⟨y,hy⟩ := (cls_zero (cycleMap (𝟙 C) (Int.castRingHom (ZMod p)) (n+1) x)).mp h
    change Cochain C (ZMod p) n at y
    obtain ⟨a,ha⟩ := lift_cochain y
    have he : reduceCochain p (x.val - d C ℤ n (n+1) a) = 0 := by
      rw [map_sub,sub_eq_zero]
      change _ = cochainMap (𝟙 C) (Int.castRingHom (ZMod p)) (n+1) _
      rw [← d_map]
      change _ = d C (ZMod p) n (n+1) (reduceCochain p a)
      rw [ha]
      exact hy.symm
    obtain ⟨b,hb⟩ := divide_cochain hp.ne' he
    have hc : d C ℤ (n+1) (n+2) b = 0 := by
      apply cancel_cochain hp.ne'
      rw [← map_smul,← hb,map_sub,hd,d_d,sub_zero]
    let v : cocycles C ℤ (n+1) := ⟨b,hc⟩
    have hv : (p : ℤ) • v = x - intoCycles C ℤ (n+1) a := Subtype.ext hb.symm
    refine ⟨cls v,?_⟩
    change (p : ℤ) • cls v = cls x
    rw [cls,← map_smul,hv,map_sub,sub_eq_self]
    exact (cls_zero _).mpr ⟨a,rfl⟩
  rintro ⟨v,rfl⟩
  rw [map_smulₛₗ,map_natCast,ZMod.natCast_self,zero_smul]

theorem reduce_zero (hn : 0 < n) (u : Singular X ℤ 2) :
    reduce X n u = 0 ↔ ∃ v, (n : ℤ) • v = u := by
  haveI := singular_projective X 1
  exact kernel (n := 1) hn u

end Integral

end SingularAdic

end
end ConjectureE.GeometricCohomology.Jet
