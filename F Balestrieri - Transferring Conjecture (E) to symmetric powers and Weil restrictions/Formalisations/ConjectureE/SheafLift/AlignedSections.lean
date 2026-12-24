import ConjectureE.SheafLift.CylinderRestriction

/-! # Comparison of primitives on fibrewise open subsets -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Pic
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

open Family
variable {k : Type} [Field k] {p : Y ⟶ space k}
  {f : X ⟶ Y} {q : X ⟶ line k} {s : Y ⟶ X}

abbrev cmp (s : Y ⟶ X) (U : X.Etale) : ChainMap (G X) U (G Y) (changed s U) :=
  onUnitsMap s (pullback.fst U.hom s) pullback.condition

theorem cmp_square (s : Y ⟶ X) (a : V ⟶ U) :
    (cmp s V).Square (cmp s U) a (changeMap s a) :=
  ChainMap.square s _ _ _ _ _ a _ (etaleBaseChange_square s a).w

theorem coeff_on_unit (s : Y ⟶ X) (U : X.Etale) (v : Γ(U.left,⊤)ˣ) :
    (cmp s U).coeff (unitSection X U v) =
      unitSection Y (changed s U) (unitPull (pullback.fst U.hom s) v) :=
  pull_units (U := U) (V := changed s U) s _ _ _

theorem Cylinder.coeff_surj (h : Cylinder f U) (hs : s ≫ f = 𝟙 Y) :
    Function.Surjective (cmp s U).coeff := by
  obtain ⟨r,hr⟩ := h.ret hs
  intro x
  obtain ⟨v,rfl⟩ := unit_image (changed s U) x
  refine ⟨unitSection X U (unitPull r v),?_⟩
  rw [coeff_on_unit]
  erw [unit_comp,hr,unit_id]

theorem Cylinder.coeff_inj [IsIntegral Y] (h : Cylinder f U)
    (sq : IsPullback q f (lineBase k) p) (hs : s ≫ f = 𝟙 Y) :
    Function.Injective (cmp s U).coeff := by
  intro x y e
  cases isEmpty_or_nonempty U.left with
  | inl he => exact eq_empty _ _
  | inr he =>
    obtain ⟨u,rfl⟩ := unit_image U x
    obtain ⟨v,rfl⟩ := unit_image U y
    rw [coeff_on_unit,coeff_on_unit] at e
    exact congrArg (unitSection X U) (h.inj sq hs
      ((show Function.Injective (unitSection _ (changed s U)) from
        (sectionsUnits _).injective) e))

variable {z : Rep X} {v : global (mid (G Y))}

def Aligned (s : Y ⟶ X) (z : Rep X) (v : global (mid (G Y)))
    {U : X.Etale} (x : Sec (mid (G X)) U) : Prop :=
  atTest (proj (G X)) U x = value z U ∧ (cmp s U).zero x = onTest v (changed s U)

theorem Aligned.res {x : Sec (mid (G X)) U} (hx : Aligned s z v x) (l : V ⟶ U) :
    Aligned s z v (SheafLift.res (mid (G X)) l x) := by
  constructor
  · rw [natural,hx.1,res_value]
  rw [(cmp_square s l).zero,hx.2,onTest_res]

theorem Cylinder.align (h : Cylinder f U) (hs : s ≫ f = 𝟙 Y)
    (hv : atTest (proj (G Y)) _ v = value (inverse s z) _)
    (hz : Trivial z U) : ∃ x : Sec (mid (G X)) U, Aligned s z v x := by
  obtain ⟨x,hx⟩ := hz
  obtain ⟨a,ha⟩ := exact_at (G Y) (changed s U) ((cmp s U).zero x - onTest v _) (by
    rw [map_sub,onTest,natural,hv,res_value,sub_eq_zero]
    exact at_proj (U := U) (D := changed s U) (z := z) s (pullback.fst U.hom s) pullback.condition hx)
  obtain ⟨b,rfl⟩ := h.coeff_surj hs a
  refine ⟨x - atTest (Injective.ι _) _ b,?_,?_⟩
  · rw [map_sub,proj_zero,sub_zero,hx]
  rw [map_sub,(cmp s U).inc,ha,sub_sub_cancel]

theorem Cylinder.unique [IsIntegral Y] (h : Cylinder f U)
    (sq : IsPullback q f (lineBase k) p) (hs : s ≫ f = 𝟙 Y)
    {x y : Sec (mid (G X)) U} (hx : Aligned s z v x) (hy : Aligned s z v y) : x = y := by
  obtain ⟨a,ha⟩ := exact_at (G X) U (x-y) (by rw [map_sub,hx.1,hy.1,sub_self])
  have e : a = 0 := by
    apply h.coeff_inj sq hs
    apply atTest_injective (Injective.ι (G Y)) _
    rw [← (cmp s U).inc,ha,map_sub,hx.2,hy.2,sub_self,map_zero,map_zero]
  rwa [e,map_zero,eq_comm,sub_eq_zero] at ha

end
end ConjectureE.SheafLift.Pic
