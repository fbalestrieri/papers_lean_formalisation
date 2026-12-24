import ConjectureE.ComparisonTheory.CoefficientRing

/-! # Pointed finite type models of affine morphisms -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Spread
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {Ω : Type} [Field Ω] {X Y S T V W : Scheme.{0}}
    {A B D R E : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing R] [CommRing E]

/-- An affine base over which the given field point is generic. -/
structure Stage (η : space Ω ⟶ S) where
  base : Scheme.{0}
  down : base ⟶ S
  pt : space Ω ⟶ base
  eq : pt ≫ down = η
  [aff : IsAffine base]
  [integral : IsIntegral base]
  [dense : IsDominant pt]
  [ft : LocallyOfFiniteType down]

attribute [instance] Stage.aff Stage.integral Stage.dense Stage.ft

variable {η : space Ω ⟶ S}

def Stage.comp (F : Stage η) (G : Stage F.pt) : Stage η where
  base := G.base
  down := G.down ≫ F.down
  pt := G.pt
  eq := by rw [← Category.assoc,G.eq,F.eq]

theorem relative_ring [Algebra R Ω] [Algebra R A] [Algebra.FiniteType R A]
    [Algebra Ω D] [Algebra.FiniteType Ω D] (f : A →+* D)
    (he : f.comp (algebraMap R A) = (algebraMap Ω D).comp (algebraMap R Ω)) :
    ∃ (F : Stage (spec (algebraMap R Ω))) (B : CommRingCat.{0}) (j : space D ⟶ Spec B)
      (b : Spec B ⟶ F.base) (r : Spec B ⟶ space A), LocallyOfFiniteType b ∧
      IsPullback j (spec (algebraMap Ω D)) b F.pt ∧ j ≫ r = spec f ∧
      r ≫ spec (algebraMap R A) = b ≫ F.down := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  obtain ⟨F,u,B,j,b,hft,hj,hsub,hpb⟩ := affine_ring (R := R) (Ω := Ω)
    (f '' (s : Set A)) (s.finite_toSet.image f)
  let a := algebraMap R F
  let G : Stage (spec (algebraMap R Ω)) := {
    base := space F
    down := spec a
    pt := spec (algebraMap F Ω)
    eq := spec_comp _ _
    dense := CurveMap.spec_dominant (show Function.Injective (algebraMap F Ω) from Subtype.val_injective)
    ft := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr u) }
  have hc : j.comp b = (algebraMap Ω D).comp (algebraMap F Ω) := by
    have H := hpb.w
    rw [spec_comp,spec_comp] at H
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective H)
  have ee : j.comp (b.comp a) = f.comp (algebraMap R A) := by
    rw [← RingHom.comp_assoc,hc,he]; rfl
  have H (x : A) : f x ∈ j.range := by
    have h : x ∈ Algebra.adjoin R (s : Set A) := by rw [hs]; exact Algebra.mem_top
    induction h using Algebra.adjoin_induction with
    | mem x hx => exact hsub ⟨x,hx,rfl⟩
    | algebraMap x => exact ⟨_,DFunLike.congr_fun ee x⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  obtain ⟨r,hr⟩ := factor_range j hj f H
  refine ⟨G,B,spec j,spec b,spec r,HasRingHomProperty.Spec_iff.mpr hft,hpb,
    by rw [spec_comp,hr],?_⟩
  change _ = spec b ≫ spec a
  rw [spec_comp,spec_comp]
  apply congrArg spec
  apply RingHom.ext
  intro x
  apply hj
  rw [← RingHom.comp_apply,← RingHom.comp_apply,← RingHom.comp_assoc,hr,ee]

end
end ConjectureE.SheafLift.Spread
