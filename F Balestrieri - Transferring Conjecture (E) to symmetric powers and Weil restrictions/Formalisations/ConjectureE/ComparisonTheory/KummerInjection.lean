import ConjectureE.ComparisonTheory.SpreadLift

/-! # Injectivity on degree-two Kummer cohomology under extension of an algebraically closed field -/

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

open Link TopologicalSpace

theorem equality [IsAffine S] [IsLocallyNoetherian S] [IsSeparated p]
    [Flat p] [LocallyOfFiniteType p] [QuasiCompact p] (h : IsPullback i q p η)
    (hn : 0 < n) {x y : Sheaf.H.{0} (μ X n) 2}
    (e : rootsPullback i n 2 x = rootsPullback i n 2 y) :
    ∃ F : Stage η, rootsPullback (lower p F) n 2 x = rootsPullback (lower p F) n 2 y := by
  obtain ⟨z,rfl⟩ := cohom_surjective _ x
  obtain ⟨w,rfl⟩ := cohom_surjective _ y
  rw [← roots_cohom,← roots_cohom,cohom_eq,← map_sub] at e
  obtain ⟨F,G,hl⟩ := spread_lift h hn e
  let d := pullback.snd p F.down
  let v := lower d G ≫ lower p F
  have E : rootsPullback v n 2 (cohom _ z) = rootsPullback v n 2 (cohom _ w) := by
    rw [← roots_cohom,← roots_cohom,cohom_eq,← map_sub]
    exact hl
  let r := (transition_cart (p := p) F G).isoPullback.hom
  have eq : r ≫ v = lower p (F.comp G) := by
    rw [show v = _ ≫ _ from rfl,← Category.assoc,
      show r ≫ lower d G = transition p F G from IsPullback.isoPullback_hom_fst _]
    exact transition_fst ..
  exact ⟨F.comp G,by rw [← eq,rootsPullback_comp,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,E]⟩

variable {k : Type} [Field k] [IsAlgClosed k]

theorem rational (p : S ⟶ space k) [LocallyOfFiniteType p] [Nonempty S] :
    ∃ s, s ≫ p = 𝟙 _ := by
  haveI : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x,hx⟩ := (dense_iff_closure_eq.mpr (closure_closedPoints (X := S))).nonempty
  exact ⟨pointOfClosedPoint p x hx,pointOfClosedPoint_comp p x hx⟩

/-- Injectivity uses only separation and finite type over the smaller
field. No properness, smoothness or restriction on the characteristic
is needed for this direction. -/
theorem injective {p : X ⟶ space k} {s : space Ω ⟶ space k}
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (h : IsPullback i q p s) (hn : 0 < n) :
    Function.Injective (rootsPullback i n 2) := by
  intro x y he
  obtain ⟨F,hF⟩ := equality h hn he
  obtain ⟨t,ht⟩ := rational F.down
  let a := pullback.lift (𝟙 X) (p ≫ t) (show 𝟙 X ≫ p = (p ≫ t) ≫ F.down by
    rw [Category.id_comp,Category.assoc,ht,Category.comp_id])
  have ha : a ≫ lower p F = 𝟙 X := pullback.lift_fst ..
  have e := congrArg (rootsPullback a n 2) hF
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,ha,rootsPullback_id,
    ← AddMonoidHom.comp_apply,← rootsPullback_comp,ha,rootsPullback_id] at e
  exact e

end
end ConjectureE.SheafLift.Spread
