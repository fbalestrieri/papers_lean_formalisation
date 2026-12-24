import ConjectureE.ComparisonTheory.CoverModel
import ConjectureE.SheafLift.FiniteRoots

/-! # Descending regular functions on affine charts -/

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
    {P Q L M : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω} {i : Y ⟶ X}
    {η : space Ω ⟶ S}

theorem enough_constants [IsAffine S] (η : space Ω ⟶ S)
    (s : Set Γ(space Ω,⊤)) (hs : s.Finite) :
    ∃ F : Stage η, s ⊆ Set.range F.pt.appTop.hom := by
  let R := Γ(S,⊤)
  let A := Γ(space Ω,⊤)
  letI : Algebra R A := η.appTop.hom.toAlgebra
  let B := Algebra.adjoin R s
  let v := spec (algebraMap R B)
  let u := spec (algebraMap B A)
  haveI : LocallyOfFiniteType v := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr (Algebra.FiniteType.adjoin_of_finite hs))
  haveI : IsDominant u := CurveMap.spec_dominant (show Function.Injective (algebraMap B A) from
    Subtype.val_injective)
  have e : u ≫ v = Spec.map η.appTop := spec_comp _ _
  let F : Stage η := {
    base := space B
    down := v ≫ S.isoSpec.inv
    pt := (space Ω).isoSpec.hom ≫ u
    eq := by rw [Category.assoc,← Category.assoc u,e,← Category.assoc,
      Scheme.isoSpec_hom_naturality,Category.assoc,Iso.hom_inv_id,Category.comp_id] }
  refine ⟨F,fun x hx => ?_⟩
  let b : B := ⟨x,Algebra.subset_adjoin hx⟩
  refine ⟨(Scheme.ΓSpecIso (.of B)).inv.hom b,?_⟩
  have H : (Scheme.ΓSpecIso (.of B)).inv ≫ F.pt.appTop = CommRingCat.ofHom (algebraMap B A) := by
    change _ ≫ ((space Ω).toSpecΓ ≫ u).appTop = _
    rw [Scheme.Hom.comp_appTop,← Category.assoc,show u = Spec.map _ from rfl,
      ← Scheme.ΓSpecIso_inv_naturality,Category.assoc,Scheme.toSpecΓ_appTop]
    exact (congrArg (CommRingCat.ofHom (algebraMap B A) ≫ ·) (Scheme.ΓSpecIso A).inv_hom_id).trans
      (Category.comp_id _)
  exact ConcreteCategory.congr_hom H b

theorem finite_inputs {A B D R : CommRingCat.{0}} {a : R ⟶ A} {b : R ⟶ B}
    {f : A ⟶ D} {g : B ⟶ D} (h : IsPushout a b f g) (x : D) :
    ∃ s : Set B, s.Finite ∧ ∀ T : Subring D, (∀ y, f.hom y ∈ T) →
      (∀ y ∈ s, g.hom y ∈ T) → x ∈ T := by
  let P (x : D) := ∃ s : Set B, s.Finite ∧ ∀ T : Subring D, (∀ y, f.hom y ∈ T) →
    (∀ y ∈ s, g.hom y ∈ T) → x ∈ T
  have a₀ (y : A) : P (f.hom y) := ⟨∅,Set.finite_empty,fun _ e _ => e _⟩
  have b₀ (y : B) : P (g.hom y) := ⟨{y},Set.finite_singleton _,fun _ _ e => e y rfl⟩
  have combine {u v : D} (hu : P u) (hv : P v) (op : D → D → D)
      (cl : ∀ T : Subring D, u ∈ T → v ∈ T → op u v ∈ T) : P (op u v) := by
    obtain ⟨s,hs,us⟩ := hu
    obtain ⟨t,ht,vt⟩ := hv
    exact ⟨s ∪ t,hs.union ht,fun T e l => cl T (us T e (fun y hy => l y (Or.inl hy)))
      (vt T e (fun y hy => l y (Or.inr hy)))⟩
  let C : Subring D := {
    carrier := {x | P x}
    zero_mem' := by simpa only [map_zero] using a₀ 0
    one_mem' := by simpa only [map_one] using a₀ 1
    add_mem' := fun hu hv => combine hu hv (· + ·) (fun _ => add_mem)
    mul_mem' := fun hu hv => combine hu hv (· * ·) (fun _ => mul_mem)
    neg_mem' := by
      rintro x ⟨s,hs,H⟩
      exact ⟨s,hs,fun T e l => neg_mem (H T e l)⟩ }
  exact pushout_generation h C a₀ b₀ x

theorem regular_function [IsAffine S] [IsAffine X] (h : IsPullback i q p η)
    (x : Γ(Y,⊤)) :
    ∃ (F : Stage η) (y : Γ(pullback p F.down,⊤)), (liftPoint h F).appTop.hom y = x := by
  obtain ⟨s,hs,H⟩ := finite_inputs (isPushout_appTop_of_isPullback h) x
  obtain ⟨F,hF⟩ := enough_constants η s hs
  refine ⟨F,H (liftPoint h F).appTop.hom.range ?_ ?_⟩
  · intro y
    refine ⟨(pullback.fst p F.down).appTop.hom y,?_⟩
    exact ConcreteCategory.congr_hom (by rw [← Scheme.Hom.comp_appTop,liftPoint_fst] :
      (pullback.fst p F.down).appTop ≫ (liftPoint h F).appTop = i.appTop) y
  · intro y hy
    obtain ⟨z,rfl⟩ := hF hy
    refine ⟨(pullback.snd p F.down).appTop.hom z,?_⟩
    exact ConcreteCategory.congr_hom (by rw [← Scheme.Hom.comp_appTop,liftPoint_snd,
      Scheme.Hom.comp_appTop] :
      (pullback.snd p F.down).appTop ≫ (liftPoint h F).appTop = F.pt.appTop ≫ q.appTop) z

end
end ConjectureE.SheafLift.Spread
