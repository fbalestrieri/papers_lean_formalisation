import ConjectureE.GeometricCohomology.Restriction.UniversalCoefficient

/-! # Cokernels of cohomological restriction for homology surjections -/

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

/-- Restrict integral cohomology to those homology classes that vanish
after pushforward. -/
def onKernel (f : C ⟶ D) (n : ℕ) :
    H C ℤ n →ₗ[ℤ] (LinearMap.ker (push f n) →ₗ[ℤ] ℤ) :=
  (LinearMap.lcomp ℤ ℤ (LinearMap.ker (push f n)).subtype).comp (universal C ℤ n)

theorem pull_le_kernel (f : C ⟶ D) (n : ℕ) :
    LinearMap.range (pull f ℤ n) ≤ LinearMap.ker (onKernel f n) := by
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  change universal C ℤ n (pull f ℤ n x) z.val = 0
  rw [universal_pull,show push f n z.val = 0 from z.property,map_zero]

theorem kernel_le_pull (f : C ⟶ D)
    [Module.Projective ℤ (C.X (n-1))] [Module.Projective ℤ (homology C n)]
    [Module.Projective ℤ (D.X n)]
    (hf : Function.Surjective (push f (n+1))) :
    LinearMap.ker (onKernel f (n+1)) ≤ LinearMap.range (pull f ℤ (n+1)) := by
  intro x hx
  let p := push f (n+1)
  have he : LinearMap.ker p ≤ LinearMap.ker (universal C ℤ (n+1) x) :=
    fun z hz => DFunLike.congr_fun (LinearMap.mem_ker.mp hx) (⟨z,hz⟩ : LinearMap.ker p)
  let a := (LinearMap.ker p).liftQ (universal C ℤ (n+1) x) he
  let b := p.quotKerEquivOfSurjective hf
  haveI : Module.Projective ℤ (D.X (n+1-1)) := by rw [Nat.add_sub_cancel]; infer_instance
  obtain ⟨y,hy⟩ := universal_surjective (C := D) (K := ℤ) (n := n+1)
    (a.comp b.symm.toLinearMap)
  refine ⟨y,universal_injective (LinearMap.ext fun z => ?_)⟩
  rw [universal_pull,hy,LinearMap.comp_apply,LinearEquiv.coe_coe]
  change a (b.symm (p z)) = _
  rw [← LinearMap.quotKerEquivOfSurjective_apply_mk p hf,show p.quotKerEquivOfSurjective hf = b
    from rfl,LinearEquiv.symm_apply_apply]
  rfl

abbrev restrictionCoker (f : C ⟶ D) (n : ℕ) :=
  H C ℤ n ⧸ LinearMap.range (pull f ℤ n)

def cokerMap (f : C ⟶ D) (n : ℕ) :
    restrictionCoker f n →ₗ[ℤ] (LinearMap.ker (push f n) →ₗ[ℤ] ℤ) :=
  (LinearMap.range (pull f ℤ n)).liftQ (onKernel f n) (pull_le_kernel f n)

theorem cokerMap_injective (f : C ⟶ D)
    [Module.Projective ℤ (C.X (n-1))] [Module.Projective ℤ (homology C n)]
    [Module.Projective ℤ (D.X n)]
    (hf : Function.Surjective (push f (n+1))) :
    Function.Injective (cokerMap f (n+1)) :=
  LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ (kernel_le_pull f hf))

theorem restrictionCoker_free (f : C ⟶ D)
    [Module.Projective ℤ (C.X (n-1))] [Module.Projective ℤ (homology C n)]
    [Module.Projective ℤ (D.X n)] [Module.Finite ℤ (homology C (n+1))]
    (hf : Function.Surjective (push f (n+1))) :
    Module.Finite ℤ (restrictionCoker f (n+1)) ∧ Module.Free ℤ (restrictionCoker f (n+1)) := by
  let g := cokerMap f (n+1)
  have hg := cokerMap_injective f hf
  haveI : Module.Finite ℤ (restrictionCoker f (n+1)) := Module.Finite.of_injective g hg
  haveI : Module.IsTorsionFree ℤ (restrictionCoker f (n+1)) :=
    Function.Injective.moduleIsTorsionFree g hg g.map_smul
  exact ⟨inferInstance,inferInstance⟩

end
end ConjectureE.GeometricCohomology.Lefschetz
