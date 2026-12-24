import ConjectureE.BrauerGeometry.TracePicard
import ConjectureE.BrauerGeometry.TraceNormalized

/-! # Eliminating the arithmetic Picard obstruction on the ordered open -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open RootTrace
variable [CharZero k] (p : X ⟶ space k) {n : ℕ} [GeometricallyIntegral p]
  [IsSeparated p] [Smooth p]
local notation "μ" => KummerSequence.rootsOfUnity

open Third

omit [GeometricallyIntegral p] [IsSeparated p] [Smooth p] in
theorem finite_trivial [QuasiCompact p] (hn : 0 < n) (hz : FirstZeros p)
    (z : integers X ⟶ nextObj (μ X n)) :
    ∃ (L : Level k) (v : Sec (mid (μ X n)) (baseTest p L)),
      atTest (proj (μ X n)) _ v = value z (baseTest p L) := by
  let L : Level k := ⊥
  let y := atTest (Injective.ι _) (baseTest p L) (value z _)
  have he : atTest (last (μ X n)) _ y = 0 := proj_zero _ _ _
  obtain ⟨E,h,b,hb⟩ := ChartAt.first_dies hn (hz n hn) L _ he
  refine ⟨E,b,atTest_injective (Injective.ι _) _ ?_⟩
  unfold y at hb
  rw [step_apply,← natural,res_value] at hb
  exact hb

theorem arithmetic_picard [QuasiCompact p] (hn : 0 < n) (hz : FirstZeros p)
    (x : Pic.H X) (hx : n • x = 0) : x = 0 := by
  haveI := power_epi p hn
  obtain ⟨d,rfl⟩ := (kummer_image_iff _ n 1 x).mpr hx
  obtain ⟨a,rfl⟩ := shift_surjective 0 d
  obtain ⟨z,rfl⟩ := Ext.addEquiv₀.symm.surjective a
  let f := kummerInclusion X n
  let w := z ≫ nextMap f
  have h := shift_map (𝟭 (Ab X)) f (Ext.mk₀.{0} z)
  rw [mapExt_id,mapExt_id,extPost,extPost,Ext.mk₀_comp_mk₀] at h
  refine h.trans ((Pic.cls_zero w).mpr ?_)
  obtain ⟨L,v,hv⟩ := finite_trivial p hn hz z
  apply descent_picard p L hz (value w _) (atTest (midMap f) _ v)
  rw [res_value]
  exact (KummerChart.proj_lift n v).trans (congrArg (atTest (nextMap f) _) hv)

end
end ConjectureE.BrauerGeometry.Trace
