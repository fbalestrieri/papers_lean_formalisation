import ConjectureE.SheafLift.KummerTrace

/-! # Local primitives and direct image classes -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.LowDegree
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 180000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {A B : Ab Y} {V : Y.Etale}

def LocallyOnto (f : A ⟶ B) := ∀ (U : Y.Etale) (b : Sec B U) (x : U.left),
  ∃ (V : Y.Etale) (i : V ⟶ U), x ∈ Set.range i.left ∧
    ∃ a : Sec A V, atTest f V a = res B i b

theorem epi_of_locallyOnto (f : A ⟶ B) (h : LocallyOnto f) : Epi f := by
  constructor
  intro C g l he
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  obtain ⟨U⟩ := W
  apply ConcreteCategory.hom_ext
  intro b
  change atTest g U b = atTest l U b
  apply eq_locally
  intro x
  obtain ⟨V,i,⟨t,ht⟩,a,ha⟩ := h U b x
  refine ⟨V,i,t,ht,?_⟩
  rw [← natural,← natural,← ha]
  exact congrArg (fun m => atTest m V a) he

theorem factor_of_local (f : A ⟶ B) [Mono f] (b : integers Y ⟶ B)
    (h : ∀ y : Y, ∃ U : Y.Etale, y ∈ Set.range U.hom ∧ ∃ a, atTest f U a = value b U) :
    ∃ a, a ≫ f = b := by
  choose T ht a ha using h
  let i (y : Y) := toTop (T y)
  have hc : Covers i := fun y => ⟨y,ht y⟩
  obtain ⟨t,he⟩ := glue_cover i hc a (by
    intro W y z u v _
    apply atTest_injective f W
    rw [natural,natural,ha,ha,res_value,res_value])
  obtain ⟨w,rfl⟩ := (sections A).surjective t
  refine ⟨w,(sections B).injective ?_⟩
  change atTest f _ (sections A w) = value b _
  exact eq_cover i hc fun y => by rw [← natural,he,ha,res_value]

variable (f : X ⟶ Y)

abbrev forward {M : Ab X} (z : integers X ⟶ M) : integers Y ⟶ (etaleDirectImage f).obj M :=
  (etaleAdj f).homEquiv _ _ ((inverseImageConstant f).hom.app Z ≫ z)

theorem forward_value {M : Ab X} (z : integers X ⟶ M) (U : Y.Etale) :
    value (forward f z) U = value z ((etaleBaseChange f).obj U) := by
  rw [forward,Adjunction.homEquiv_naturality_right]
  let c (T : Scheme.{0}) := (Functor.const T.Etaleᵒᵖ).obj Z
  have he : (toSheafify _ (c Y)).app (op U) ≫ (constantDiagonal f Z).hom.app (op U) =
      (toSheafify _ (c X)).app (op ((etaleBaseChange f).obj U)) := by
    rw [constantDiagonal,transpose_inverseImageConstant]
    exact (coefficientToDirect_app f (P:=c Y) (Q:=c X) (𝟙 _) (op U)).trans (Category.id_comp _)
  have e := ConcreteCategory.congr_hom he (ULift.up (1:ℤ))
  rw [ConcreteCategory.comp_apply] at e
  exact congrArg (atTest z ((etaleBaseChange f).obj U)) e

end
end ConjectureE.SheafLift.LowDegree
