import ConjectureE.GeometricCohomology.OpenRoots
import ConjectureE.GeometricCohomology.FirstTests

/-! # Descent of a first Kummer primitive from a dominant test -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Boundary
open LowDegree

open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace Divisor
variable {k : Type} [Field k] [CharZero k]

variable {U V W : X.Etale}

theorem compare_res (f : Y ⟶ X) {A : Ab X} {B : Ab Y}
    (b : (etaleInverseImage f).obj A ⟶ B) (a : V ⟶ U) (x : Sec A U) :
    pull f b _ (projTest_w f V) (res A a x) =
      res B (changeMap f a) (pull f b _ (projTest_w f U) x) :=
  pull_nat f b _ _ _ _ a (changeMap f a) (etaleBaseChange_square f a).w x

variable (f : Y ⟶ X)

theorem primitive_constant [IsAlgClosed k] (p : Y ⟶ space k) (hn : 0 < n)
    (z : integers X ⟶ nextObj (μ X n))
    (hz : rootsPullback f n 1 (shift (Ext.mk₀.{0} z)) = 0)
    [IsIntegral (changed f U).left] (u : Sec (mid (μ X n)) U)
    (hu : atTest (proj (μ X n)) U u = value z U) (a b : V ⟶ U) :
    pull f (mapMid _ (inverseImageRoots f n)) _ (projTest_w f V) (res _ a u) =
    pull f (mapMid _ (inverseImageRoots f n)) _ (projTest_w f V) (res _ b u) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  let c := inverseImageRoots f n
  rw [pull_first] at hz
  obtain ⟨y,hy⟩ := shift_zero _ hz
  let t := pull f (mapMid _ c) _ (projTest_w f U) u
  have ht : atTest (proj (μ Y n)) (changed f U) (t - value y (changed f U)) = 0 := by
    rw [map_sub]
    apply sub_eq_zero.mpr
    dsimp only [t]
    rw [← pull_map f _ _ _ _ (mapNext_comm _ c),hu,pull_value]
    exact congrArg (fun w => value w (changed f U)) hy.symm
  obtain ⟨g,hg⟩ := exact_at _ _ _ ht
  obtain ⟨l,rfl⟩ := labels_surjective p hζ _ g
  rw [compare_res,compare_res]
  change res _ (changeMap f a) t = res _ (changeMap f b) t
  rw [sub_eq_iff_eq_add.mp hg.symm, map_add, map_add, res_value, res_value,
    ← natural (Injective.ι _), ← natural (Injective.ι _), labels_res, labels_res]

theorem descend_primitive [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    [IsAlgClosed k] (p : Y ⟶ space k) (hn : 0 < n)
    (z : integers X ⟶ nextObj (μ X n))
    (hz : rootsPullback f n 1 (shift (Ext.mk₀.{0} z)) = 0)
    [IsIntegral (changed f U).left] (i : U ⟶ W) [Surjective i.left]
    (h : Solved n U (value z U)) : Solved n W (value z W) := by
  obtain ⟨u,hu⟩ := h
  have he (V : X.Etale) (a b : V ⟶ U) : res _ a u = res _ b u := by
    haveI := V.prop
    haveI := IsSchemeTheoreticallyDominant.of_isPullback (IsPullback.of_hasPullback V.hom f).flip
    have h₀ : atTest (proj (μ X n)) V (res _ a u - res _ b u) = 0 := by
      rw [map_sub,natural,natural,hu,res_value,res_value,sub_self]
    obtain ⟨w,hw⟩ := exact_at _ _ _ h₀
    have hw' : w = 0 := by
      apply root_injective n f _ (projTest_w f V) ((projTest f V).app_injective ⊤)
      change pull f (inverseImageRoots f n) _ (projTest_w f V) w =
        pull f (inverseImageRoots f n) _ (projTest_w f V) 0
      apply atTest_injective (Injective.ι (μ Y n)) _
      rw [map_zero,map_zero,← pull_map f _ _ _ _ (mapMid_comm _ (inverseImageRoots f n)),
        hw,map_sub,primitive_constant f p hn z hz u hu a b,sub_self]
    apply sub_eq_zero.mp
    rw [← hw,hw',map_zero]
  obtain ⟨v,hv⟩ := descend i u (fun V a b _ => he V a b)
  refine ⟨v,res_injective _ i ?_⟩
  rw [← natural,hv,hu,res_value]

end
end ConjectureE.SheafLift.Boundary
