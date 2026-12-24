import ConjectureE.GeometricCohomology.FixedSection
import ConjectureE.EtaleScheme.FibreActionKernel
import ConjectureE.EtaleScheme.FundamentalGroupMap

/-! # Functoriality of the étale fundamental group on finite covers -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.EtaleScheme
open SheafLift SheafLift.LowDegree SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}

open CategoryTheory.PreGaloisCategory Topology
variable {U V W D E : Scheme.{0}} {Ω : Type} [Field Ω] {k : Type} [Field k]
    {η : space Ω ⟶ U} {θ : space Ω ⟶ V} {ξ : space Ω ⟶ W}

theorem action_project (i : V ⟶ U) (hi : θ ≫ i = η) (g : Fundamental θ)
    (C : Cover U) (x : Points (C.over i) θ) :
    onFibre C (pushFundamental i hi g) (C.project i hi x) =
      C.project i hi (onFibre (C.over i) g x) :=
  baseAction_project i hi g C x

theorem action_compare (i : V ⟶ U) (hi : θ ≫ i = η) (g : Fundamental θ)
    {C : Cover U} {D : Cover V} (a : D.X ⟶ C.X) (ha : a ≫ C.p = D.p ≫ i)
    (x : Points D θ) (y : Points C η) (he : x.val ≫ a = y.val) :
    (onFibre C (pushFundamental i hi g) y).val = (onFibre D g x).val ≫ a := by
  let m : D ⟶ C.over i := ⟨pullback.lift a D.p ha,pullback.lift_snd ..⟩
  have hm : m.val ≫ pullback.fst C.p i = a := pullback.lift_fst ..
  have h : C.project i hi (mapPoint m x) = y := by
    apply Subtype.ext
    change (x.val ≫ m.val) ≫ pullback.fst C.p i = _
    rw [Category.assoc,hm,he]
  rw [← h,action_project,onFibre_naturality]
  change ((onFibre D g x).val ≫ m.val) ≫ pullback.fst C.p i = _
  rw [Category.assoc,hm]

theorem push_paste (i : V ⟶ U) (j : W ⟶ V) (r : W ⟶ U)
    (hi : θ ≫ i = η) (hj : ξ ≫ j = θ) (hr : ξ ≫ r = η)
    (he : j ≫ i = r) (g : Fundamental ξ) :
    pushFundamental i hi (pushFundamental j hj g) = pushFundamental r hr g := by
  apply Iso.ext
  apply NatTrans.ext
  funext C
  apply FintypeCat.hom_ext
  intro x
  change onFibre C (pushFundamental i hi (pushFundamental j hj g)) x =
    onFibre C (pushFundamental r hr g) x
  obtain ⟨y,rfl⟩ := (C.project i hi).surjective x
  obtain ⟨z,rfl⟩ := ((C.over i).project j hj).surjective y
  let a := pullback.fst (C.over i).p j ≫ pullback.fst C.p i
  have ha : a ≫ C.p = ((C.over i).over j).p ≫ r := by
    dsimp only [a]
    rw [Category.assoc,pullback.condition,← Category.assoc]
    change (pullback.fst (C.over i).p j ≫ (C.over i).p) ≫ i = _
    rw [pullback.condition,Category.assoc,he]
    rfl
  rw [action_project,action_project]
  apply Subtype.ext
  rw [action_compare r hr g a ha z _ (Category.assoc ..).symm]
  exact Category.assoc ..

theorem continuous_push (i : V ⟶ U) (hi : θ ≫ i = η) :
    Continuous (pushFundamental i hi) := by
  apply continuous_of_continuousAt_one
  rw [(autEmbedding_isClosedEmbedding (fibreFunctor η)).isInducing.continuousAt_iff,continuousAt_pi]
  intro C
  apply ContinuousAt.congr_of_eventuallyEq (f := fun _ => 1) continuousAt_const
  have ho := open_kernel (η := θ) (C.over i)
  filter_upwards [ho.mem_nhds (Subgroup.one_mem _)] with g hg
  apply Iso.ext
  apply FintypeCat.hom_ext
  intro x
  change onFibre C (pushFundamental i hi g) x = x
  obtain ⟨z,rfl⟩ := (C.project i hi).surjective x
  rw [action_project,show onFibre (C.over i) g = 1 from hg]
  rfl

end
end ConjectureE.EtaleScheme
