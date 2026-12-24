import ConjectureE.SheafLift.ChartComparison

/-! # Lifting local sections on geometric charts -/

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

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} {E F : Level k}

namespace ChartAt
variable {C D : ChartAt p E}

def arrowOf (l : C.T ⟶ D.T) (h : l ≫ D.proj = C.proj) : Arrow C D :=
  let e : (C.g ≫ l.left) ≫ D.proj.left = C.V.hom ≫ toLevel p E := by
    rw [Category.assoc,show l.left ≫ D.proj.left = C.proj.left from congrArg (fun m => m.left) h]
    exact C.cross_level
  ⟨l,MorphismProperty.Over.homMk (D.level_cart.lift _ _ e) (D.level_cart.lift_snd ..),
    h,(D.level_cart.lift_fst ..).symm⟩

def aboveArrow {U : X.Etale} (a : U ⟶ baseTest p E) (l : U ⟶ C.T) (h : l ≫ C.proj = a) :
    Arrow (above a) C := arrowOf l (h.trans (above_proj _).symm)

theorem Arrow.surj_high (a : Arrow C D) [Surjective a.low.left] : Surjective a.high.left :=
  MorphismProperty.of_isPullback (P := @Surjective) a.cart inferInstance

theorem surj_of_proj (C : ChartAt p E) [Surjective C.proj.left] : Surjective C.V.hom :=
  MorphismProperty.of_isPullback (P := @Surjective) C.level_cart inferInstance

theorem proj_of_surj (C : ChartAt p E) [Surjective C.V.hom] : Surjective C.proj.left := by
  haveI : Surjective C.terminal.high.left := inferInstanceAs (Surjective C.V.hom)
  exact C.terminal.surj

theorem terminal_comp (a : Arrow C D) : a.high ≫ D.terminal.high = C.terminal.high :=
  MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w a.high)

variable [CharZero k] [LocallyOfFiniteType p] {M N : Ab (geometricSpace p)}

theorem affine_cover (C : ChartAt p E) [IsAffine C.T.left] (φ : M ⟶ N) [Epi φ] (x : Sec N C.V) :
    ∃ (F : Level k) (h : E ≤ F) (R : ChartAt p F) (_ : IsAffine R.T.left)
      (a : Arrow R (C.up h)) (_ : Surjective a.high.left) (y : Sec M R.V),
      atTest φ _ y = res N a.high x := by
  haveI := isAffine_of_isAffineHom C.g
  obtain ⟨V,u,v,hV,_,hu,hv⟩ := sheafEpi_singleAffineCover φ x
  obtain ⟨F,h,R,hR,a,e,he,ha⟩ := C.affine_refine u
  haveI : IsIso e.left :=
    inferInstanceAs (IsIso ((MorphismProperty.Over.forget @Etale ⊤ _ ⋙ Over.forget _).map e))
  haveI : Surjective a.high.left := by
    rw [ha]
    change Surjective (e.left ≫ u.left)
    infer_instance
  refine ⟨F,h,R,hR,a,inferInstance,res M e v,?_⟩
  change atTest φ _ v = res N u x at hv
  rw [natural,hv,res_comp,ha]
  rfl

theorem cover (C : ChartAt p E) [CompactSpace C.T.left] (φ : M ⟶ N) [Epi φ] (x : Sec N C.V) :
    ∃ (F : Level k) (h : E ≤ F) (R : ChartAt p F) (_ : IsAffine R.T.left)
      (a : Arrow R (C.up h)) (_ : Surjective a.high.left) (y : Sec M R.V),
      atTest φ _ y = res N a.high x := by
  obtain ⟨U,l,_,hU,_,hl,_⟩ :=
    sheafEpi_singleAffineCover (𝟙 (integers X)) (0 : Sec (integers X) C.T)
  let D := above (l ≫ C.proj)
  let b : Arrow D C := aboveArrow (l ≫ C.proj) l rfl
  haveI : Surjective b.low.left := hl
  haveI := b.surj_high
  haveI : IsAffine D.T.left := hU
  obtain ⟨F,h,R,hR,a,ha,y,hy⟩ := D.affine_cover φ (res N b.high x)
  refine ⟨F,h,R,hR,a.comp (b.up h),inferInstanceAs (Surjective (a.high.left ≫ b.high.left)),y,?_⟩
  exact hy.trans (res_comp N a.high (b.up h).high x)

theorem cover_step (C : ChartAt p E) [CompactSpace C.T.left] (x : Sec (one N) C.V)
    (hx : atTest (last N) _ x = 0) :
    ∃ (F : Level k) (h : E ≤ F) (R : ChartAt p F) (_ : IsAffine R.T.left)
      (a : Arrow R (C.up h)) (_ : Surjective a.high.left) (y : Sec (mid N) R.V),
      atTest (step N) _ y = res (one N) a.high x := by
  obtain ⟨v,hv⟩ := exact_at (nextObj N) _ x hx
  obtain ⟨F,h,R,hR,a,ha,y,hy⟩ := C.cover (SheafLift.proj N) v
  exact ⟨F,h,R,hR,a,ha,y,by
    rw [step_apply,hy,natural]
    exact congrArg (res (one N) a.high) hv⟩

end ChartAt

end
end ConjectureE.SheafLift
