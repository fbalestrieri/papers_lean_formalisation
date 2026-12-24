import ConjectureE.SymmetricModels.Configuration

/-! # Descent of maps on ordered tuples with distinct images -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]
open Symmetric
variable {U V W : Scheme.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : X ⟶ space k} {r : Y ⟶ space k} {s : U ⟶ space k} {t : V ⟶ space k}

theorem descend_on_fields [CharZero k] (s : U ⟶ space k) [Smooth s]
    (t : V ⟶ space k) [IsSeparated t] (q : W ⟶ U) [IsFinite q] [Etale q] [Surjective q]
    (g : W ⟶ V) (hg : g ≫ t = q ≫ s)
    (h : ∀ (L : Type) [Field L] (a b : space L ⟶ W), a ≫ q = b ≫ q → a ≫ g = b ≫ g) :
    ∃ f : U ⟶ V, q ≫ f = g ∧ f ≫ t = s := by
  let e := pullback.fst q q
  let d := pullback.snd q q
  haveI : ∀ x : (pullback q q : Scheme.{0}), IsDomain ((pullback q q).presheaf.stalk x) :=
    EtaleScheme.stalk_over_field (e ≫ q ≫ s)
  haveI : AlgebraicGeometry.IsReduced (pullback q q : Scheme.{0}) := isReduced_of_isReduced_stalk _
  have he : e ≫ g = d ≫ g := by
    apply ext_of_fromSpecResidueField_eq _ _ t Set.univ dense_univ
    · intro x _
      rw [← Category.assoc,← Category.assoc]
      apply h
      rw [Category.assoc,Category.assoc,pullback.condition]
    rw [Category.assoc,Category.assoc,hg,pullback.condition_assoc]
  have equal {Z : Scheme.{0}} (f a : Z ⟶ W) (eq : f ≫ q = a ≫ q) : f ≫ g = a ≫ g := by
    have H := congrArg (fun z => pullback.lift f a eq ≫ z) he
    simpa only [e,d,pullback.lift_fst_assoc,pullback.lift_snd_assoc] using H
  haveI : Flat q := (Etale.iff_flat_and_formallyUnramified.mp inferInstance).1
  refine ⟨_,EffectiveEpi.fac q g equal,(cancel_epi q).mp ?_⟩
  rw [← Category.assoc,EffectiveEpi.fac,hg]

end
end ConjectureE.BrauerGeometry.Trace
