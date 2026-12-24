import ConjectureE.ComparisonTheory.PairModels

/-! # A smooth integral parameter scheme for a geometric Kummer class -/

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

local notation "μ" => KummerSequence.rootsOfUnity
variable {U U₁ U₂ U₃ : X.Etale} {D D₁ D₂ D₃ : Y.Etale}
    {E E₁ E₂ E₃ : T.Etale} {j : T ⟶ Y} {n : ℕ}

open TopologicalSpace
variable {k : Type} [Field k] [CharZero k] {p : X ⟶ space k} {s : space Ω ⟶ space k}

theorem Stage.smooth (F : Stage s) : ∃ G : Stage F.pt, Smooth (F.comp G).down := by
  haveI := LocallyOfFiniteType.isLocallyNoetherian F.down
  haveI : AlgebraicGeometry.IsNoetherian F.base :=
    (AlgebraicGeometry.isNoetherian_iff _).mpr ⟨inferInstance,inferInstance⟩
  have hc := (NoetherianSpace.isCompact (F.down.smoothLocus : Set F.base)).isConstructible
    F.down.smoothLocus.isOpen
  obtain ⟨G,hG,e⟩ := shrink F.pt hc.compl
    (not_not_intro F.down.genericPoint_mem_smoothLocus_of_perfectField)
  rw [compl_compl] at e
  refine ⟨G,?_⟩
  change Smooth (G.down ≫ F.down)
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique fun x _ => e ⟨x,rfl⟩

theorem smooth_model (h : IsPullback i q p s) {x : Sheaf.H.{0} (μ Y n) 2}
    (hx : HasModel h x) :
    ∃ (F : Stage s) (_ : Smooth F.down) (z : Sheaf.H.{0} (μ (pullback p F.down) n) 2),
      rootsPullback (liftPoint h F) n 2 z = x := by
  obtain ⟨F,z,rfl⟩ := hx
  obtain ⟨G,hG⟩ := F.smooth
  exact ⟨F.comp G,hG,rootsPullback (transition p F G) n 2 z,by
    rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,liftPoint_transition]⟩

end
end ConjectureE.SheafLift.Spread
