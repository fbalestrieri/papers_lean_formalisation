import ConjectureE.SheafLift.ReducedComparison
import ConjectureE.SheafLift.UnitResolution

/-! # Reduced lifts near any point of an étale test -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Support
open Infinitesimal UnitChart
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {U V W T : X.Etale} {A B : Ab X}
local notation "G" => multiplicativeGroup X

variable {m : ℕ} {k : Type} [Field k] (p : X ⟶ space k) [Smooth p]

include p in
theorem lift_at (f : A ⟶ B) [Epi f] (x : Sec B U) (t : U.left) :
    ∃ (V : X.Etale) (i : V ⟶ U), IsIntegral V.left ∧ IsAffine V.left ∧
      t ∈ Set.range i.left ∧ ∃ y : Sec A V, atTest f V y = res _ i x := by
  letI : Sheaf.IsLocallySurjective f :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{0} f).mpr inferInstance
  obtain ⟨W,j,w,⟨a,ha⟩,_,hw⟩ :=
    (etaleSieve_cover_iff _ _).mp (Presheaf.imageSieve_mem X.smallEtaleTopology f.hom x) t
  obtain ⟨V,l,hV,h',_,v,hv⟩ := pointed p W w
  refine ⟨V,l ≫ j,hV,h',⟨v,(congrArg j.left hv).trans hw⟩,res A l a,?_⟩
  rw [natural,show atTest f W a = res _ j x from ha,res_comp]

include p in
theorem step_at {x : Sec (one G) U} (hx : atTest (last G) U x = 0) (t : U.left) :
    ∃ (V : X.Etale) (i : V ⟶ U), IsIntegral V.left ∧ IsAffine V.left ∧
      t ∈ Set.range i.left ∧ ∃ y : Sec (mid G) V, atTest (step G) V y = res _ i x := by
  obtain ⟨z,hz⟩ := exact_at (nextObj G) U x hx
  obtain ⟨V,i,hV,ha,ht,y,hy⟩ := lift_at p (proj G) z t
  exact ⟨V,i,hV,ha,ht,y,by rw [step_apply,hy,natural,hz]⟩

variable [CharZero k]

include p in
theorem reduce_at [IsIntegral U.left] [IsAffine U.left] (m : ℕ)
    (y c : Sec (one G) U) (gy : gen (one G) U y = 0) (gc : gen (one G) U c = 0)
    (t : Sec (mid G) U) (ht : atTest (step G) U t = (m+1) • y - c)
    (x : U.left) :
    ∃ (V : X.Etale) (i : V ⟶ U), IsIntegral V.left ∧ IsAffine V.left ∧
      x ∈ Set.range i.left ∧ ∃ z : Sec (one G) V,
        atTest (last G) V z = res _ i (atTest (last G) U y) ∧
        gen (one G) V z = 0 ∧ Reduced m (res _ i c) z := by
  obtain ⟨d,r,s,hx,gd,he,hr⟩ := reduce_fraction p m t
    (by rw [ht,map_sub,map_nsmul,gy,gc,smul_zero,sub_zero]) x
  let V := basic U s
  let i := away U s
  haveI : Nonempty V.left := ⟨⟨x,hx⟩⟩
  haveI : IsIntegral V.left := isIntegral_of_isOpenImmersion i.left
  have h0 := (map_ne_zero_iff _ (app_injective i)).mp (power_free_ne_zero hr)
  refine ⟨V,i,inferInstance,inferInstance,⟨⟨x,hx⟩,rfl⟩,
    res _ i (y - atTest (step G) U d),?_,?_,res _ i (t - (m+1) • d),_,?_,hr,?_⟩
  · rw [natural,map_sub,last_zero,sub_zero]
  · rw [gen_res,map_sub,gy,gd,sub_zero,map_zero]
  · rw [natural,map_sub,map_nsmul,ht]
    simp only [map_sub,map_nsmul,smul_sub,one,mid]
    abel
  · rw [gen_res,map_sub,map_nsmul,he,add_sub_cancel_left,log_res i h0]

include p in
theorem reduced_lift_at (m : ℕ) {z : Sec (two G) U} (hz : gen (two G) U z = 0)
    {c : Sec (one G) U} (hc : atTest (last G) U c = (m+1) • z) (gc : gen (one G) U c = 0)
    (t : U.left) :
    ∃ (V : X.Etale) (i : V ⟶ U), IsIntegral V.left ∧ IsAffine V.left ∧
      t ∈ Set.range i.left ∧ ∃ y : Sec (one G) V, atTest (last G) V y = res _ i z ∧
        gen (one G) V y = 0 ∧ Reduced m (res _ i c) y := by
  obtain ⟨W,j,_,_,⟨w,hw⟩,a,ha⟩ := lift_at p (last G) z t
  obtain ⟨y,hy,gy⟩ := supported_lift (z := res _ j z) (by rw [gen_res,hz,map_zero]) ⟨a,ha⟩
  have he : atTest (last G) W ((m+1) • y - res _ j c) = 0 := by
    rw [map_sub,map_nsmul,natural,hy,hc,map_nsmul,sub_self]
  obtain ⟨T,f,_,_,⟨v,hv⟩,b,hb⟩ := step_at p he w
  rw [map_sub,map_nsmul] at hb
  obtain ⟨V,i,hV,hi,⟨x,hx⟩,y',hy',gy',hr⟩ := reduce_at p m (res _ f y) (res _ f (res _ j c))
    (by rw [gen_res,gy,map_zero]) (by rw [gen_res,gen_res,gc,map_zero,map_zero]) b hb v
  refine ⟨V,i ≫ f ≫ j,hV,hi,⟨x,?_⟩,y',?_,gy',?_⟩
  · exact (congrArg (fun z => j.left (f.left z)) hx).trans ((congrArg j.left hv).trans hw)
  · rw [hy',natural,hy,res_comp,res_comp,Category.assoc]
  · simpa only [res_comp,Category.assoc] using hr
end
end ConjectureE.SheafLift.Support
