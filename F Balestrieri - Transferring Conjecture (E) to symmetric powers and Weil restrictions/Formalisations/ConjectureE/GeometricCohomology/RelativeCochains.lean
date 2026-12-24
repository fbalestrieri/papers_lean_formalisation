import ConjectureE.GeometricCohomology.CycleEvaluation
import Mathlib.Algebra.Exact

/-! # Relative cochains and exactness of restriction -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Cohomology

open CategoryTheory AlgebraicTopology

variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}

variable {f : C ⟶ D}

abbrev res (f : C ⟶ D) (K : Type) [CommRing K] (n : ℕ) :
    Cochain D K n →ₗ[K] Cochain C K n := cochainMap f (RingHom.id _) n

abbrev rCochain (f : C ⟶ D) (K : Type) [CommRing K] (n : ℕ) :=
  LinearMap.ker (res f K n)

abbrev rCycles (f : C ⟶ D) (K : Type) [CommRing K] (n : ℕ) :=
  cocycles D K n ⊓ rCochain f K n

def intoRelative (f : C ⟶ D) (K : Type) [CommRing K] (n : ℕ) :
    rCochain f K (n-1) →ₗ[K] rCycles f K n :=
  ((d D K (n-1) n).domRestrict _).codRestrict _ (fun x => by
    refine ⟨d_d x.val _ _,?_⟩
    change res f K n (d D K (n-1) n x.val) = 0
    rw [res,← d_map,show cochainMap f (RingHom.id K) (n-1) x.val = 0 from x.property,map_zero])

abbrev rBoundaries (f : C ⟶ D) (K : Type) [CommRing K] (n : ℕ) :=
  LinearMap.range (intoRelative f K n)

/-- Cohomology of cochains whose restriction to the subcomplex is zero. -/
abbrev Relative (f : C ⟶ D) (K : Type) [CommRing K] (n : ℕ) :=
  rCycles f K n ⧸ rBoundaries f K n

abbrev rCls (x : rCycles f K n) : Relative f K n := (rBoundaries f K n).mkQ x

theorem rCls_zero (x : rCycles f K n) :
    rCls x = 0 ↔
      ∃ y : Cochain D K (n-1), res f K _ y = 0 ∧ d D K (n-1) n y = x.val := by
  rw [rCls,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨y,h⟩ => ⟨y.val,y.property,congrArg Subtype.val h⟩,
    fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,Subtype.ext h⟩⟩

def forgetRel (f : C ⟶ D) (K : Type) [CommRing K] (n : ℕ) :
    Relative f K n →ₗ[K] H D K n :=
  (rBoundaries f K n).mapQ (boundaries D K n) (Submodule.inclusion inf_le_left) (by
    rintro _ ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩)

/-- Exactness of the pair at the absolute cohomology. -/
theorem exact_restriction (h : Function.Surjective (res f K (n-1))) :
    Function.Exact (forgetRel f K n) (pull f K n) := by
  intro z
  constructor
  · intro hz
    obtain ⟨x,rfl⟩ := (boundaries D K n).mkQ_surjective z
    obtain ⟨y,hy⟩ := (cls_zero (cycleMap f (RingHom.id K) n x)).mp hz
    obtain ⟨a,rfl⟩ := h y
    have hr : x.val - d D K (n-1) n a ∈ rCycles f K n := by
      refine ⟨(cocycles D K n).sub_mem x.property (d_d a _ _),?_⟩
      apply LinearMap.mem_ker.mpr
      rw [map_sub,sub_eq_zero]
      exact hy.symm.trans (d_map f (RingHom.id K) a n)
    refine ⟨rCls ⟨_,hr⟩,?_⟩
    change cls (x - intoCycles D K n a) = cls x
    rw [cls,map_sub]
    exact sub_eq_self.mpr ((cls_zero _).mpr ⟨a,rfl⟩)
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (rBoundaries f K n).mkQ_surjective y
    have he : cycleMap f (RingHom.id K) n ⟨x.val,x.property.1⟩ = 0 := Subtype.ext x.property.2
    change cls (cycleMap f (RingHom.id K) n ⟨x.val,x.property.1⟩) = 0
    rw [he,cls,map_zero]

end Node.Cohomology

end
end ConjectureE.GeometricCohomology
