import ConjectureE.SheafLift.GlobalLiftModel

/-! # Vanishing of geometric Kummer H¹ for simply connected varieties -/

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

variable {X : Scheme.{0}} {A : Ab X} {k : Type} [Field k] {n : ℕ}

theorem first_zero_of_lift
    (h : ∀ z : global (nextObj A), ∃ x : global (mid A), atTest (proj A) _ x = z) :
    Subsingleton (Sheaf.H.{0} A 1) := by
  have H (a : Sheaf.H.{0} A 1) : a = 0 := by
    obtain ⟨b,rfl⟩ := shift_surjective 0 a
    obtain ⟨g,rfl⟩ := Ext.addEquiv₀.symm.surjective b
    obtain ⟨x,hx⟩ := h (sections _ g)
    obtain ⟨y,rfl⟩ := (sections _).surjective x
    have e : y ≫ proj A = g := (sections _).injective hx
    change shift (Ext.mk₀.{0} g) = 0
    rw [← e,shift,← Ext.mk₀_comp_mk₀,Ext.comp_assoc_of_second_deg_zero]
    have hz : (Ext.mk₀.{0} (proj A)).comp (exact_row A).extClass (zero_add 1) = 0 :=
      (exact_row A).comp_extClass
    rw [hz,Ext.comp_zero]
  exact ⟨fun a b => (H a).trans (H b).symm⟩

theorem finite_section [Nonempty X] [IsAlgClosed k] (p : X ⟶ space k) [Smooth p] [QuasiCompact p]
    (h : TrivialCovers X) (T : X.Etale) [IsFinite T.hom] [Surjective T.hom] :
    Nonempty (Brauer.topTest X ⟶ T) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨t,_⟩ := T.hom.surjective x
  obtain ⟨W,_,hc,hw⟩ := CoverDescent.component (T.hom ≫ p) {t} isPreconnected_singleton
    (Set.singleton_nonempty _)
  haveI := h _ (W.ι ≫ T.hom) hc inferInstance inferInstance
  let a := inv (W.ι ≫ T.hom) ≫ W.ι
  have he : a ≫ T.hom = 𝟙 _ := by
    rw [show a = _ ≫ _ from rfl,Category.assoc,IsIso.inv_hom_id]
  exact ⟨MorphismProperty.Over.homMk a he⟩

theorem first_zero [Nonempty X] [IsAlgClosed k] [CharZero k] (p : X ⟶ space k)
    [Smooth p] [QuasiCompact p] (h : TrivialCovers X) (hn : 0 < n) :
    Subsingleton (Sheaf.H.{0} (rootsOfUnity X n) 1) := by
  apply first_zero_of_lift
  intro z
  obtain ⟨T,_,_,x,hx⟩ := LocalModels.global_cover z (KummerChart.around z p hn)
  obtain ⟨a⟩ := finite_section p h T
  refine ⟨res _ a x,?_⟩
  rw [natural,hx,onTest_res,onTest,show toTop (Brauer.topTest X) = 𝟙 _ from
    (Brauer.terminalTest _).hom_ext _ _,res_id]

theorem simply_connected_first [CharZero k] (p : X ⟶ space k)
    [Smooth p] [QuasiCompact p] [GeometricallyIntegral p]
    (h : GeometricallySimplyConnected p) (hn : 0 < n) : FirstZero p n := by
  haveI : IsIntegral (geometricSpace p) :=
    GeometricallyIntegral.geometrically_isIntegral (f := p)
      (fieldExtensionMap (AlgebraicClosure k)) _ _ (IsPullback.of_hasPullback ..)
  haveI : Smooth (geometricStructure p) :=
    inferInstanceAs (Smooth (pullback.snd p (fieldExtensionMap (AlgebraicClosure k))))
  haveI : QuasiCompact (geometricStructure p) :=
    inferInstanceAs (QuasiCompact (pullback.snd p (fieldExtensionMap (AlgebraicClosure k))))
  exact first_zero (geometricStructure p) h hn

end
end ConjectureE.SheafLift
