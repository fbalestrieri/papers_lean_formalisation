import ConjectureE.SheafLift.LocalUnits

/-! # Local coordinates on a Kummer torsor -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {U V R : X.Etale} {A B : Ab X}

namespace KummerChart

abbrev G (X : Scheme.{0}) := multiplicativeGroup X
abbrev M (X : Scheme.{0}) (n : ℕ) := rootsOfUnity X n
abbrev incl (X : Scheme.{0}) (n : ℕ) := kummerInclusion X n

abbrev liftMap (X : Scheme.{0}) (n : ℕ) : mid (M X n) ⟶ mid (G X) :=
  mapMid (𝟭 (Ab X)) (incl X n)
abbrev classMap (X : Scheme.{0}) (n : ℕ) : nextObj (M X n) ⟶ nextObj (G X) :=
  mapNext (𝟭 (Ab X)) (incl X n)

theorem lift_inc (n : ℕ) (u : Sec (M X n) U) :
    atTest (liftMap X n) _ (atTest (Injective.ι (M X n)) _ u) =
      atTest (Injective.ι (G X)) _ (atTest (incl X n) _ u) := by
  have he : Injective.ι (M X n) ≫ liftMap X n = incl X n ≫ Injective.ι (G X) :=
    mapMid_comm (𝟭 (Ab X)) _
  exact DFunLike.congr_fun (congrArg (fun m => atTest m U) he) u

theorem proj_lift (n : ℕ) (x : Sec (mid (M X n)) U) :
    atTest (proj (G X)) _ (atTest (liftMap X n) _ x) =
      atTest (classMap X n) _ (atTest (proj (M X n)) _ x) := by
  have he : proj (M X n) ≫ classMap X n = liftMap X n ≫ proj (G X) :=
    mapNext_comm (𝟭 (Ab X)) _
  exact DFunLike.congr_fun (congrArg (fun m => atTest m U) he.symm) x

theorem separate (n : ℕ) {x y : Sec (mid (M X n)) U}
    (h : atTest (proj (M X n)) _ x = atTest (proj (M X n)) _ y)
    (e : atTest (liftMap X n) _ x = atTest (liftMap X n) _ y) : x = y := by
  obtain ⟨u,hu⟩ := exact_at (M X n) _ (x-y) (by rw [map_sub,h,sub_self])
  have he : u = 0 := by
    apply atTest_injective (incl X n) U
    apply atTest_injective (Injective.ι (G X)) U
    rw [← lift_inc,hu,map_sub,e,sub_self,map_zero,map_zero]
  rw [he,map_zero] at hu
  exact sub_eq_zero.mp hu.symm

theorem adjust_lift (n : ℕ) (x : Sec (mid (M X n)) U) (t : Sec (mid (G X)) U)
    (h : atTest (proj (G X)) _ t = atTest (proj (G X)) _ (atTest (liftMap X n) _ x))
    (e : n • t = n • atTest (liftMap X n) _ x) :
    ∃ y : Sec (mid (M X n)) U, atTest (proj (M X n)) _ y = atTest (proj (M X n)) _ x ∧
      atTest (liftMap X n) _ y = t := by
  obtain ⟨u,hu⟩ := exact_at (G X) _ (t - atTest (liftMap X n) _ x)
    (by rw [map_sub,h,sub_self])
  obtain ⟨a,rfl⟩ := (root_iff n U u).mpr (by
    apply atTest_injective (Injective.ι (G X)) U
    rw [map_nsmul,hu,smul_sub,e,sub_self,map_zero])
  exact ⟨atTest (Injective.ι (M X n)) _ a + x,by rw [map_add,proj_zero,zero_add],
    by rw [map_add,lift_inc,hu,sub_add_cancel]⟩

theorem nsmul_incl (X : Scheme.{0}) (n : ℕ) : n • incl X n = 0 := by
  have he : incl X n ≫ (n • 𝟙 (G X)) = 0 := kernel.condition _
  rwa [Preadditive.comp_nsmul,Category.comp_id] at he

def power (X : Scheme.{0}) (n : ℕ) : nextObj (M X n) ⟶ mid (G X) :=
  cokernel.desc (Injective.ι (M X n)) (n • liftMap X n) (by
    have he : Injective.ι (M X n) ≫ liftMap X n = incl X n ≫ Injective.ι (G X) :=
      mapMid_comm (𝟭 (Ab X)) _
    rw [Preadditive.comp_nsmul,he,← Preadditive.nsmul_comp,nsmul_incl,zero_comp])

theorem power_proj (X : Scheme.{0}) (n : ℕ) :
    proj (M X n) ≫ power X n = n • liftMap X n := cokernel.π_desc ..

theorem proj_power (X : Scheme.{0}) (n : ℕ) :
    power X n ≫ proj (G X) = n • classMap X n := by
  have he : proj (M X n) ≫ classMap X n = liftMap X n ≫ proj (G X) :=
    mapNext_comm (𝟭 (Ab X)) _
  rw [← cancel_epi (proj (M X n)),← Category.assoc,power_proj,
    Preadditive.nsmul_comp,Preadditive.comp_nsmul,he]

theorem test_nsmul (i : A ⟶ B) (n : ℕ) (u : Sec A U) :
    atTest (n • i) U u = n • atTest i U u := by
  let F := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{0} ⋙ (evaluation _ _).obj (op U)
  change (F.map (n • i)).hom u = _
  rw [F.map_nsmul,AddCommGrpCat.hom_nsmul,AddMonoidHom.nsmul_apply]
  rfl

theorem power_lift (n : ℕ) (x : Sec (mid (M X n)) U) :
    atTest (power X n) _ (atTest (proj (M X n)) _ x) = n • atTest (liftMap X n) _ x :=
  (DFunLike.congr_fun (congrArg (fun m => atTest m U) (power_proj X n)) x).trans
    (test_nsmul _ _ _)

theorem datum (n : ℕ) (z : Sec (nextObj (M X n)) U) (b : Sec (mid (G X)) U)
    (hb : atTest (proj (G X)) _ b = atTest (classMap X n) _ z) :
    ∃ a : Sec (G X) U, atTest (Injective.ι (G X)) _ a = atTest (power X n) _ z - n • b := by
  apply exact_at
  rw [map_sub,map_nsmul,hb,sub_eq_zero]
  exact (DFunLike.congr_fun (congrArg (fun m => atTest m U) (proj_power X n)) z).trans
    (test_nsmul _ _ _)

theorem lift_test [CompactSpace U.left] (n : ℕ)
    (z : Sec (nextObj (M X n)) U) (t : Sec (mid (G X)) U)
    (ht : atTest (proj (G X)) _ t = atTest (classMap X n) _ z)
    (he : n • t = atTest (power X n) _ z) :
    ∃ x : Sec (mid (M X n)) U, atTest (proj (M X n)) _ x = z ∧ atTest (liftMap X n) _ x = t := by
  obtain ⟨V,l,x,_,_,hl,hx⟩ := sheafEpi_singleAffineCover (proj (M X n)) z
  change atTest (proj (M X n)) V x = res _ l z at hx
  obtain ⟨y,hy,hy'⟩ := adjust_lift n x (res _ l t)
    (by rw [natural,ht,proj_lift,hx,natural])
    (by rw [← map_nsmul,he,← power_lift,hx,natural])
  rw [hx] at hy
  obtain ⟨u,hu⟩ := descend l y (by
    intro W a b e
    apply separate n
    · rw [natural,natural,hy,res_comp,res_comp,e]
    · rw [natural,natural,hy',res_comp,res_comp,e])
  exact ⟨u,res_injective _ l (by rw [← natural,hu,hy]),
    res_injective _ l (by rw [← natural,hu,hy'])⟩

end KummerChart

end
end ConjectureE.SheafLift
