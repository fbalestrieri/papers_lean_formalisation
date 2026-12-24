import ConjectureE.GeometricCohomology.SplitPoint

/-! # Trivialising all fibres of an étale cover at once -/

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

/-- Distinct sections of a separated étale morphism on a connected base
are disjoint, including over any geometric test point. -/
theorem eq_at_point [PreconnectedSpace V] (C : Cover U) {i : V ⟶ U}
    {s t : V ⟶ C.X} (hs : s ≫ C.p = i) (ht : t ≫ C.p = i)
    (θ : space Ω ⟶ V) (he : θ ≫ s = θ ≫ t) : s = t := by
  let d := pullback.diagonal C.p
  let a := pullback.lift s t (hs.trans ht.symm)
  have hc : IsClopen (Set.range d) := ⟨d.isClosedMap.isClosed_range,d.isOpenMap.isOpen_range⟩
  have ha : θ ≫ a = (θ ≫ s) ≫ d := by
    apply pullback.hom_ext <;> simp only [a,d,Category.assoc,pullback.lift_fst,
      pullback.lift_snd,pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id]
    exact he.symm
  let x := IsLocalRing.closedPoint Ω
  have hr : Set.range a ⊆ Set.range d := (isPreconnected_range a.continuous).subset_isClopen hc
    ⟨a (θ x),Set.mem_range_self _,(θ ≫ s) x,congrArg (fun u => u x) ha.symm⟩
  have h := IsOpenImmersion.lift_fac d a hr
  have hx : a ≫ pullback.fst C.p C.p = a ≫ pullback.snd C.p C.p := by
    rw [← h,Category.assoc,Category.assoc]
    exact congrArg (_ ≫ ·) ((pullback.diagonal_fst C.p).trans (pullback.diagonal_snd C.p).symm)
  exact (pullback.lift_fst ..).symm.trans (hx.trans (pullback.lift_snd ..))

def Splits (C : Cover U) (i : V ⟶ U) : Prop :=
  ∀ {K : Type} [Field K] (t : space K ⟶ V) (y : Points C (t ≫ i)),
    ∃ s : V ⟶ C.X, s ≫ C.p = i ∧ t ≫ s = y.val

theorem splitting_cover (p : U ⟶ space k) [Smooth p] [QuasiCompact p] (η : space Ω ⟶ U)
    [IsAlgClosed Ω] (C : Cover U) :
    ∃ (D : Cover U) (_ : IsIntegral D.X), Splits C D.p := by
  obtain ⟨D,x,hD,hx⟩ := C.split_point p η
  refine ⟨D,hD,?_⟩
  intro K _ t y
  obtain ⟨z,rfl⟩ := (C.project D.p rfl).surjective y
  obtain ⟨s,hs,he⟩ := (C.over D.p).split_at (D.p ≫ p) hx z
  refine ⟨s ≫ pullback.fst C.p D.p,?_,?_⟩
  · rw [Category.assoc,pullback.condition,← Category.assoc]
    exact (congrArg (· ≫ D.p) hs).trans (Category.id_comp _)
  · rw [← Category.assoc,he]
    rfl

end Cover

end
end ConjectureE.EtaleScheme
