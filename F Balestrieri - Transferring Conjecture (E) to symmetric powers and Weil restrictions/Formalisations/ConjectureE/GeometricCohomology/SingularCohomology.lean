import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-! # Cohomology of the dual of an integral chain complex -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Cohomology

open CategoryTheory AlgebraicTopology

variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}

abbrev Cochain (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (K : Type) [CommRing K] (n : ℕ) :=
  C.X n →ₗ[ℤ] K

def d (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (K : Type) [CommRing K] (a b : ℕ) :
    Cochain C K a →ₗ[K] Cochain C K b :=
  LinearMap.lcomp K K (C.d b a).hom

theorem d_apply (x : Cochain C K a) (y : C.X b) :
    d C K a b x y = x ((C.d b a).hom y) := rfl

theorem d_d (x : Cochain C K a) (b n : ℕ) : d C K b n (d C K a b x) = 0 := by
  ext y
  rw [d_apply,d_apply,← LinearMap.comp_apply (C.d b a).hom,← ModuleCat.hom_comp,C.d_comp_d,
    ModuleCat.hom_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

abbrev cocycles (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (K : Type) [CommRing K] (n : ℕ) :=
  LinearMap.ker (d C K n (n+1))

def intoCycles (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (K : Type) [CommRing K] (n : ℕ) :
    Cochain C K (n-1) →ₗ[K] cocycles C K n :=
  (d C K (n-1) n).codRestrict _ (fun x => d_d x _ _)

abbrev boundaries (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (K : Type) [CommRing K] (n : ℕ) :=
  LinearMap.range (intoCycles C K n)

abbrev H (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (K : Type) [CommRing K] (n : ℕ) :=
  cocycles C K n ⧸ boundaries C K n

abbrev cls (x : cocycles C K n) : H C K n := (boundaries C K n).mkQ x

theorem cls_zero (x : cocycles C K n) :
    cls x = 0 ↔ ∃ y : Cochain C K (n-1), d C K (n-1) n y = x.val := by
  rw [cls,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨y,h⟩ => ⟨y,congrArg Subtype.val h⟩,fun ⟨y,h⟩ => ⟨y,Subtype.ext h⟩⟩

theorem exact_of_vanishing [Subsingleton (H C K (n+1))]
    {x : Cochain C K (n+1)} (hx : d C K (n+1) (n+2) x = 0) :
    ∃ y : Cochain C K n, d C K n (n+1) y = x :=
  (cls_zero ⟨x,hx⟩).mp (Subsingleton.elim _ _)

/-- The chain complex used below is mathlib's singular chain
complex with integral coefficients. -/
abbrev chains (X : TopCat.{0}) :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj X

abbrev Singular (X : TopCat.{0}) (K : Type) [CommRing K] (n : ℕ) :=
  H (chains X) K n

end Node.Cohomology

end
end ConjectureE.GeometricCohomology
