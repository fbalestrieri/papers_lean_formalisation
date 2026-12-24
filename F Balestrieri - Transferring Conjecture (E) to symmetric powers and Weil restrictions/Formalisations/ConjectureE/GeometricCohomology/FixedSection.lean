import ConjectureE.SheafLift.FibreSections
import ConjectureE.SheafLift.FibrationKummer

/-! # Sections of a finite étale cover from invariant geometric points -/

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
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {U V : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {η : space Ω ⟶ U} {k : Type} [Field k]

/-- A single geometric fibre detects a degree-one finite étale cover.
Apply nonemptiness to the complement of the diagonal. -/
theorem Cover.iso_of_singleton [PreconnectedSpace U] (C : Cover U) [Nonempty C.X]
    (x : Points C η) (h : ∀ y : Points C η, x = y) : IsIso C.p := by
  let d := pullback.diagonal C.p
  let f := pullback.fst C.p C.p
  let g := pullback.snd C.p C.p
  haveI : Surjective d := by
    have H : Set.range d = Set.univ := by
      by_contra hn
      let V : (pullback C.p C.p).Opens :=
        ⟨(Set.range d)ᶜ,d.isClosedMap.isClosed_range.isOpen_compl⟩
      haveI : IsClosedImmersion V.ι := by
        apply IsClosedImmersion.of_isPreimmersion
        rw [Scheme.Opens.range_ι]
        exact d.isOpenMap.isOpen_range.isClosed_compl
      let D : Cover U := ⟨V.toScheme,V.ι ≫ f ≫ C.p⟩
      haveI : Nonempty D.X := Set.nonempty_coe_sort.mpr (Set.nonempty_compl.mpr hn)
      obtain ⟨z⟩ := D.nonempty η
      let l := z.val ≫ V.ι
      have hl : (l ≫ f) ≫ C.p = η := by
        rw [Category.assoc]
        exact (Category.assoc ..).trans z.property
      have hl' : (l ≫ g) ≫ C.p = η := by
        rw [Category.assoc,← show f ≫ C.p = g ≫ C.p from pullback.condition,
          ← Category.assoc,hl]
      have e : l ≫ f = l ≫ g := congrArg Subtype.val
        ((h ⟨_,hl⟩).symm.trans (h ⟨_,hl'⟩))
      have he : (l ≫ f) ≫ d = l := by
        apply pullback.hom_ext <;> simp only [Category.assoc,d,pullback.diagonal_fst,
          pullback.diagonal_snd,Category.comp_id]
        · rfl
        · exact e
      let w := IsLocalRing.closedPoint Ω
      have hV : l w ∈ V := (z.val w).property
      exact hV ⟨(l ≫ f) w,congrArg (fun m => m w) he⟩
    exact ⟨Set.range_eq_univ.mp H⟩
  haveI := Flat.isIso_of_surjective_of_mono d
  have hfg : f = g := (cancel_epi d).mp
    ((pullback.diagonal_fst C.p).trans (pullback.diagonal_snd C.p).symm)
  haveI : Mono C.p := ⟨fun a b e =>
    (pullback.lift_fst a b e).symm.trans
      ((congrArg (fun u => pullback.lift a b e ≫ u) hfg).trans (pullback.lift_snd a b e))⟩
  have hc : IsClopen (Set.range C.p) :=
    ⟨C.p.isClosedMap.isClosed_range,C.p.isOpenMap.isOpen_range⟩
  haveI : Surjective C.p := ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty C.p))⟩
  exact Flat.isIso_of_surjective_of_mono C.p

end
end ConjectureE.EtaleScheme
