import ConjectureE.GeometricCohomology.SingularHomotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Integral singular homology and evaluation of cohomology classes -/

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

/-- Integral boundaries inside the cycle module from mathlib's short
complex in degree `n`. -/
abbrev boundaryInto (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :
    C.X (n+1) →ₗ[ℤ] cycles C n := (C.sc' (n+1) n (n-1)).moduleCatToCycles

abbrev homology (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :=
  cycles C n ⧸ LinearMap.range (boundaryInto C n)

def homologyIso (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :
    C.homology n ≅ ModuleCat.of ℤ (homology C n) :=
  C.homologyIsoSc' (n+1) n (n-1) (by simp) (by cases n <;> simp) ≪≫
    (C.sc' (n+1) n (n-1)).moduleCatHomologyIso

abbrev homCls (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :
    cycles C n →ₗ[ℤ] homology C n := (LinearMap.range (boundaryInto C n)).mkQ

theorem homCls_zero (z : cycles C n) :
    homCls C n z = 0 ↔ ∃ x : C.X (n+1), (C.d (n+1) n).hom x = z.val := by
  rw [homCls,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨x,h⟩ => ⟨x,congrArg Subtype.val h⟩,fun ⟨x,h⟩ => ⟨x,Subtype.ext h⟩⟩

def cyclePushLinear (f : C ⟶ D) (n : ℕ) : cycles C n →ₗ[ℤ] cycles D n where
  toFun := cyclePush f n
  map_add' := map_add _
  map_smul' := by
    intro t x
    exact Subtype.ext ((f.f n).hom.map_smul t x.val)

def push (f : C ⟶ D) (n : ℕ) : homology C n →ₗ[ℤ] homology D n :=
  (LinearMap.range (boundaryInto C n)).mapQ (LinearMap.range (boundaryInto D n))
    (cyclePushLinear f n) (by
      rintro _ ⟨z,rfl⟩
      exact ⟨(f.f (n+1)).hom z,Subtype.ext
        (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.comm (n+1) n)) z)⟩)

def pairCycles (x : H C K n) : cycles C n →ₗ[ℤ] K where
  toFun z := evaluate K z x
  map_add' := by
    obtain ⟨u,rfl⟩ := (boundaries C K n).mkQ_surjective x
    exact fun z w => map_add u.val z.val w.val
  map_smul' := by
    obtain ⟨u,rfl⟩ := (boundaries C K n).mkQ_surjective x
    exact fun t z => u.val.map_smul t z.val

def pairHomology (x : H C K n) : homology C n →ₗ[ℤ] K :=
  (LinearMap.range (boundaryInto C n)).liftQ (pairCycles x) (by
    obtain ⟨u,rfl⟩ := (boundaries C K n).mkQ_surjective x
    rintro _ ⟨z,rfl⟩
    exact DFunLike.congr_fun (show d C K n (n+1) u.val = 0 from u.property) z)

/-- The universal coefficient map for integral chains and arbitrary
commutative coefficient rings. -/
def universal (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (K : Type) [CommRing K] (n : ℕ) :
    H C K n →ₗ[K] (homology C n →ₗ[ℤ] K) where
  toFun := pairHomology
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := (LinearMap.range (boundaryInto C n)).mkQ_surjective z
    exact map_add (evaluate K u) x y
  map_smul' := by
    intro t x
    apply LinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := (LinearMap.range (boundaryInto C n)).mkQ_surjective z
    exact map_smul (evaluate K u) t x

theorem universal_pull (f : C ⟶ D) (x : H D K n) (z : homology C n) :
    universal C K n (pull f K n x) z = universal D K n x (push f n z) := by
  obtain ⟨u,rfl⟩ := (LinearMap.range (boundaryInto C n)).mkQ_surjective z
  exact evaluate_pull f u x

end
end ConjectureE.GeometricCohomology.Lefschetz
