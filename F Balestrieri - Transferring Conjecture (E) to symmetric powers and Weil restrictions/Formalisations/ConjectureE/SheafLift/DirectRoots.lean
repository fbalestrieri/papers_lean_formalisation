import ConjectureE.SheafLift.SectionFunctions

/-! # Roots of unity on the base of a smooth proper fibration -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.LowDegree
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

theorem direct_test (f : X ⟶ Y) (n : ℕ) (T : Y.Etale) (x : Sec (μ Y n) T) :
    atTest (direct f n) T x = (usual n f T).coeff x := by
  have e : toChanged f (projTest f T) (projTest_w f T) = 𝟙 (changed f T) := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · exact (toChanged_fst ..).trans (Category.id_comp _).symm
    · exact MorphismProperty.Over.w _
  change _ = res _ (toChanged f (projTest f T) (projTest_w f T)) (atTest (direct f n) T x)
  rw [e,res_id]

theorem direct_bijective (f : X ⟶ Y) (n : ℕ) (T : Y.Etale)
    (h : Function.Bijective (projTest f T).appTop.hom) :
    Function.Bijective (atTest (direct f n) T) := by
  constructor
  · intro a b he
    rw [direct_test,direct_test] at he
    exact root_injective n f _ _ h.1 he
  intro x
  obtain ⟨v,hv⟩ := (Units.map_bijective (f := (projTest f T).appTop.hom.toMonoidHom)
    h).2 (rootUnit (T := changed f T) n x)
  obtain ⟨z,hz⟩ := root_from_unit n f _ (projTest_w f T) h.1 x v hv
  exact ⟨z,(direct_test f n T z).trans hz⟩

theorem iso_of_local_bijective {A B : Ab Y} (f : A ⟶ B)
    (h : ∀ (U : Y.Etale) (t : U.left), ∃ (V : Y.Etale) (i : V ⟶ U),
      t ∈ Set.range i.left ∧ Function.Bijective (atTest f V)) : IsIso f := by
  haveI : Epi f := epi_of_locallyOnto f (by
    intro U x t
    obtain ⟨V,i,ht,he⟩ := h U t
    exact ⟨V,i,ht,he.2 _⟩)
  haveI : Mono f := by
    constructor
    intro C g l he
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    obtain ⟨U⟩ := W
    apply ConcreteCategory.hom_ext
    intro x
    change atTest g U x = atTest l U x
    apply eq_locally
    intro t
    obtain ⟨V,i,⟨a,ha⟩,hb⟩ := h U t
    refine ⟨V,i,a,ha,hb.1 ?_⟩
    rw [natural,natural]
    exact congrArg (fun m => res B i (atTest m U x)) he
  exact isIso_of_mono_of_epi f

variable {k : Type} [Field k] [CharZero k] (p : Y ⟶ space k) [Smooth p]

include p in
theorem direct_iso (f : X ⟶ Y) [Smooth f] [IsProper f] [GeometricallyIntegral f] (n : ℕ) :
    IsIso (direct f n) := by
  apply iso_of_local_bijective
  intro U t
  obtain ⟨V,j,hj,h⟩ := test_bijective p f U t
  exact ⟨V,j,hj,direct_bijective f n V h⟩

end
end ConjectureE.SheafLift.LowDegree
