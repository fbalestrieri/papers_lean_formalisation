import ConjectureE.GeometricCohomology.PushFundamental

/-! # Simultaneously splitting a finite étale cover -/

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

namespace Cover

variable {C : Cover U} {K : Type} [Field K]

theorem pointed_fixed (C : Cover U) (x : Points C η)
    (γ : Fundamental x.val) : onFibre C (pushFundamental C.p x.property γ) x = x := by
  let T : Cover C.X := ⟨C.X,𝟙 _⟩
  let y : Points T x.val := ⟨x.val,Category.comp_id _⟩
  have he : onFibre T γ y = y := by
    apply Subtype.ext
    exact (Category.comp_id _).symm.trans (onFibre T γ y).property
  apply Subtype.ext
  rw [action_compare C.p x.property γ (𝟙 C.X) (Category.id_comp _)
    y x (Category.comp_id _),he]
  exact Category.comp_id _

/-- After one finite étale base change, the fundamental group acts trivially. -/
theorem split_point (p : U ⟶ space k) [Smooth p] [QuasiCompact p] (η : space Ω ⟶ U)
    (C : Cover U) :
    ∃ (D : Cover U) (x : Points D η), IsIntegral D.X ∧
      ∀ γ : Fundamental x.val, ∀ z : Points (C.over D.p) x.val,
        onFibre (C.over D.p) γ z = z := by
  obtain ⟨D,x,hD,h⟩ := integral_detection p (open_kernel (η := η) C) (Subgroup.one_mem _)
  refine ⟨D,x,hD,fun γ z => ?_⟩
  have hg : onFibre C (pushFundamental D.p x.property γ) = 1 :=
    h _ (D.pointed_fixed x γ)
  apply (C.project D.p x.property).injective
  rw [← action_project,hg]
  rfl

/-- A trivial action at one point gives a section through every point,
including those with different algebraically closed residue fields. -/
theorem split_at [IsAlgClosed Ω] [IsIntegral U] (p : U ⟶ space k) [Smooth p] [QuasiCompact p]
    (C : Cover U) (h : ∀ γ : Fundamental η, ∀ z : Points C η, onFibre C γ z = z)
    {t : space K ⟶ U} (y : Points C t) :
    ∃ s : U ⟶ C.X, s ≫ C.p = 𝟙 _ ∧ t ≫ s = y.val := by
  obtain ⟨W,hw,hi,hc⟩ := integral_neighbourhood (C.p ≫ p) y.val
  let D : Cover U := ⟨W.toScheme,W.ι ≫ C.p⟩
  let a : D ⟶ C := ⟨W.ι,rfl⟩
  haveI : IsIntegral D.X := hi
  obtain ⟨x⟩ := D.nonempty η
  haveI : IsIso D.p := D.iso_of_singleton x (by
    intro z
    obtain ⟨γ,rfl⟩ := transitive D x z
    have e : mapPoint a (onFibre D γ x) = mapPoint a x := by
      rw [← onFibre_naturality,h]
    exact Subtype.ext ((cancel_mono W.ι).mp (congrArg Subtype.val e.symm)))
  let u := IsOpenImmersion.lift W.ι y.val hw
  have he : u ≫ W.ι = y.val := IsOpenImmersion.lift_fac ..
  have hu : u ≫ D.p = t := by
    change u ≫ W.ι ≫ C.p = _
    rw [← Category.assoc,he,y.property]
  refine ⟨inv D.p ≫ W.ι,?_,?_⟩
  · rw [Category.assoc]
    exact IsIso.inv_hom_id _
  · rw [← Category.assoc,← he]
    exact congrArg (· ≫ W.ι) ((IsIso.comp_inv_eq _).mpr hu.symm)

end Cover

end
end ConjectureE.EtaleScheme
