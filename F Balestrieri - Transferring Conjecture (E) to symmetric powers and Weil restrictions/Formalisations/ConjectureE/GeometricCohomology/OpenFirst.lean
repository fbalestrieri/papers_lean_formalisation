import ConjectureE.GeometricCohomology.DominantPrimitive

/-! # Detection of first Kummer classes on any nonempty open -/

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

theorem full_component [PreconnectedSpace X] [Nonempty Y] (p : Y ⟶ X)
    [IsFinite p] [Etale p] : Surjective p := by
  have hc : IsClopen (Set.range p) := ⟨p.isClosedMap.isClosed_range,p.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty p))⟩

/-- A global first cocycle admits a primitive on a connected finite étale cover. -/
theorem integral_cover [IsIntegral X] (p : X ⟶ space k) [Smooth p] [QuasiCompact p]
    (hn : 0 < n) (z : integers X ⟶ nextObj (μ X n)) :
    ∃ U : X.Etale, IsFinite U.hom ∧ Surjective U.hom ∧ IsIntegral U.left ∧
      Solved n U (value z U) := by
  obtain ⟨T,_,_,x,hx⟩ := LocalModels.global_cover (sections _ z) (KummerChart.around _ p hn)
  haveI := T.prop
  obtain ⟨t,_⟩ := T.hom.surjective (Classical.arbitrary X)
  obtain ⟨O,_,hi,hc⟩ := EtaleScheme.integral_neighbourhood (T.hom ≫ p)
    (T.left.fromSpecResidueField t)
  let U : X.Etale := MorphismProperty.Over.mk ⊤ (O.ι ≫ T.hom) (by infer_instance)
  let a : U ⟶ T := MorphismProperty.Over.homMk O.ι rfl
  refine ⟨U, inferInstanceAs (IsFinite (O.ι ≫ T.hom)), full_component (X := X) (O.ι ≫ T.hom),
    hi,res _ a x,?_⟩
  rw [natural,hx,onTest,sections_apply,res_value,res_value]

theorem solved_zero (z : integers X ⟶ nextObj (μ X n))
    (h : Solved n (Brauer.topTest X) (value z (Brauer.topTest X))) :
    shift (Ext.mk₀.{0} z) = 0 := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,rfl⟩ := (sections _).surjective x
  have e : y ≫ proj (μ X n) = z := (sections _).injective hx
  rw [← e,shift,← Ext.mk₀_comp_mk₀,Ext.comp_assoc_of_second_deg_zero]
  have hz : (Ext.mk₀.{0} (proj (μ X n))).comp (exact_row (μ X n)).extClass (zero_add 1) = 0 :=
    (exact_row _).comp_extClass
  rw [hz,Ext.comp_zero]

theorem open_first_injective [IsAlgClosed k] [IsIntegral X] [Nonempty Y]
    (p : X ⟶ space k) [Smooth p] [QuasiCompact p] (f : Y ⟶ X)
    [IsOpenImmersion f] (hn : 0 < n) : Function.Injective (rootsPullback f n 1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨d,rfl⟩ := shift_surjective 0 c
  obtain ⟨z,rfl⟩ := Ext.addEquiv₀.symm.surjective d
  change rootsPullback f n 1 (shift (Ext.mk₀.{0} z)) = 0 at hc
  change shift (Ext.mk₀.{0} z) = 0
  obtain ⟨U,_,hs,_,hu⟩ := integral_cover p hn z
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  haveI := CurveMap.open_dominant_map f
  haveI := IsSchemeTheoreticallyDominant.of_isDominant f
  haveI := changed_nonempty f U
  haveI : IsIntegral (changed f U).left :=
    isIntegral_of_isOpenImmersion (X := (changed f U).left) (Y := U.left) (projTest f U)
  haveI : Surjective (toTop U).left := hs
  exact solved_zero z (descend_primitive f (f ≫ p) hn z hc (toTop U) hu)

end
end ConjectureE.SheafLift.Boundary
