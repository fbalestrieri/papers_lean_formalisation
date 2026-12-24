import Transfer.WeilKummerPair
import ConjectureE.Weil.WeilGeometry
import ConjectureE.ComparisonTheory.EnlargeProjective
import ConjectureE.SheafLift.ProductConeKummer

/-! # The geometric product decomposition in §6

The product has vanishing first Kummer cohomology. Summing pullbacks
along its projections is bijective in degree two. The hypotheses here
are first cohomology vanishing on the individual smooth projective
factors, as supplied by the Picard calculation.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Weil.Kummer
open SheafLift SheafLift.RootTrace Infinitesimal
open AuxiliaryProduct ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

local instance : MorphismProperty.IsMultiplicative (@Smooth : MorphismProperty Scheme.{0}) where
  id_mem S := inferInstanceAs (Smooth (𝟙 S))

variable {k : Type} [Field k] {m n : ℕ}

theorem projective_product (B : Fin m → Over (space k)) (h : ∀ i, ProjectiveOver (B i).hom) :
    ProjectiveOver (product B).hom := by
  induction m with
  | zero =>
    let j := affinePoint (RingHom.id k) (fun _ : Fin (0+1) => 1) 0 rfl
    have hj : j ≫ projectiveStructure k 0 = 𝟙 _ := by
      rw [affinePoint_over,show CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) from rfl,
        Spec.map_id]
    exact ⟨0,j,isClosedImmersion_of_comp_eq_id (projectiveStructure k 0) j hj,hj⟩
  | succ m ih =>
    exact ComparisonTheory.Enlarge.projective _ _ (h 0) (ih (fun i => B i.succ) (fun i => h i.succ))

theorem variety_product (B : Fin m → Over (space k)) (h : ∀ i, Variety (B i).hom) :
    Variety (product B).hom :=
  ⟨property_product (@Smooth) B (fun i => (h i).smooth),
    projective_product B (fun i => (h i).projective),
    product_geometricallyIntegral B (fun i => (h i).smooth)
      (fun i => (h i).geometricallyIntegral)⟩

variable [CharZero k] [IsAlgClosed k] (e : k →+* ℂ)

include e in
theorem finite_product (B : Fin m → Over (space k)) (h : ∀ i, Variety (B i).hom)
    (hn : 0 < n) (hz : ∀ i, Subsingleton (H (B i).left n 1)) :
    Subsingleton (H (product B).left n 1) ∧ Function.Bijective (productSum B n) := by
  induction m with
  | zero =>
    exact ⟨Brauer.higher_cohomology_zero k (KummerSequence.rootsOfUnity (space k) n) 0,
      fun _ _ _ => funext (fun i => i.elim0),fun b =>
        ⟨0,(Brauer.higher_cohomology_zero k (KummerSequence.rootsOfUnity (space k) n) 1).elim _ _⟩⟩
  | succ m ih =>
    let D (i : Fin m) := B i.succ
    have hs := variety_product B h
    have hd := variety_product D (fun i => h i.succ)
    haveI := (h 0).smooth
    haveI := (h 0).geometricallyIntegral
    haveI := hd.smooth
    haveI := hd.geometricallyIntegral
    obtain ⟨x⟩ := has_point (B 0).hom
    obtain ⟨y⟩ := has_point (product D).hom
    let sq := IsPullback.of_hasPullback (B 0).hom (product D).hom
    obtain ⟨hz',inj,sur⟩ := ih D (fun i => h i.succ) (fun i => hz i.succ)
    have decomp {r : ℕ} := pair_sum (r := r) e (B 0).hom (product D).hom (h 0) hd hs hn
    refine ⟨?_,?_,?_⟩
    · have hzero (u : H (product B).left n 1) : u = 0 := by
        obtain ⟨a,b,he⟩ := decomp (by decide : 0 < 1) (by decide) hz' u
        rw [(hz 0).elim a 0,hz'.elim b 0,map_zero,map_zero,zero_add] at he
        exact he.symm
      exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
    · intro a b hab
      rw [productSum_succ,productSum_succ] at hab
      obtain ⟨h₀,h₁⟩ := binary_injective sq x y hab
      funext i
      exact Fin.cases h₀ (fun j => congrFun (inj h₁) j) i
    · intro u
      obtain ⟨a,b,he⟩ := decomp (by decide : 0 < 2) le_rfl hz' u
      obtain ⟨t,ht⟩ := sur b
      refine ⟨Fin.cons a t,?_⟩
      rw [productSum_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rw [ht]
      exact he

include e in
theorem fan_fin (B : Fin m → Over (space k)) (c : Fan B) (hc : IsLimit c)
    (h : ∀ i, Variety (B i).hom) (hn : 0 < n) (hz : ∀ i, Subsingleton (H (B i).left n 1)) :
    Subsingleton (H c.pt.left n 1) ∧
      Function.Bijective (fun a : ∀ i, H (B i).left n 2 =>
        ∑ i, rootsPullback (c.proj i).left n 2 (a i)) := by
  let f := hc.conePointUniqueUpToIso (ConjectureE.Weil.productConeLimit B)
  haveI : IsIso f.hom.left := inferInstanceAs (IsIso ((Over.forget _).map f.hom))
  have he (i) : f.hom.left ≫ (AuxiliaryProduct.projection B i).left = (c.proj i).left :=
    congrArg (fun u => u.left)
      (hc.conePointUniqueUpToIso_hom_comp (ConjectureE.Weil.productConeLimit B) ⟨i⟩)
  obtain ⟨hfirst,hsecond⟩ := finite_product e B h hn hz
  refine ⟨⟨fun x y => ?_⟩,?_⟩
  · obtain ⟨a,rfl⟩ := (roots_bijective f.hom.left n 1).2 x
    obtain ⟨b,rfl⟩ := (roots_bijective f.hom.left n 1).2 y
    exact congrArg _ (hfirst.elim a b)
  convert (roots_bijective f.hom.left n 2).comp hsecond using 1
  funext a
  rw [Function.comp_apply,productSum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← he,rootsPullback_comp,AddMonoidHom.comp_apply]
  rfl

include e in
theorem fan {I : Type} [Fintype I] (B : I → Over (space k)) (c : Fan B) (hc : IsLimit c)
    (h : ∀ i, Variety (B i).hom) (hn : 0 < n) (hz : ∀ i, Subsingleton (H (B i).left n 1)) :
    Subsingleton (H c.pt.left n 1) ∧
      Function.Bijective (fun a : ∀ i, H (B i).left n 2 =>
        ∑ i, rootsPullback (c.proj i).left n 2 (a i)) := by
  let u := (Fintype.equivFin I).symm
  obtain ⟨hfirst,hsecond⟩ := fan_fin e (fun i => B (u i)) _ ((Fan.isLimitEquivOfEquiv u c) hc)
    (fun i => h _) hn (fun i => hz _)
  let v := Equiv.piCongrLeft (fun i => H (B i).left n 2) u
  refine ⟨hfirst,?_⟩
  convert hsecond.comp v.symm.bijective using 1
  funext a
  exact (Fintype.sum_equiv u _ _ fun _ => rfl).symm

end
end ConjectureE.Transfer.Weil.Kummer
