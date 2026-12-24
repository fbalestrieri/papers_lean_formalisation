import ConjectureE.DivisionTheory.DescentBetti

/-! # Pullbacks of ordered coordinates at complex points -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal EtaleScheme SheafLift
variable {k ι : Type} [Field k] {X V T U Y Z : Scheme.{0}}
    {p : X ⟶ space k} {s : T ⟶ space k} {π : ι → (T ⟶ X)}
    {t : space k ⟶ T} {x : space k ⟶ X}

open ProjectiveSpace ComplexPoints Topology TopologicalSpace
open GeometricCohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic
open GeometricCohomology.Node.Cohomology (Singular restrict)
open SheafLift.RootTrace

variable (e : k →+* ℂ)

abbrev cc (p : X ⟶ space k) := pullback.snd p (spec e)
abbrev down (p : X ⟶ space k) := pullback.fst p (spec e)
abbrev pointsAt (p : X ⟶ space k) := points (cc e p)

def forget (p : X ⟶ space k) (v : pointsAt e p) : space ℂ ⟶ X :=
  morphism v ≫ down e p

theorem forget_over (p : X ⟶ space k) (v : pointsAt e p) :
    forget e p v ≫ p = spec e := by
  rw [forget,Category.assoc,down,pullback.condition,← Category.assoc,pt_over,
    ComparisonTheory.complex_id,Category.id_comp]

theorem forget_injective (p : X ⟶ space k) : Function.Injective (forget e p) := by
  intro z w h
  exact Subtype.ext (pullback.hom_ext h ((pt_over z).trans (pt_over w).symm))

theorem forget_onto (p : X ⟶ space k) (a : space ℂ ⟶ X) (ha : a ≫ p = spec e) :
    ∃ z, forget e p z = a :=
  ⟨ComparisonTheory.atComplex a ha,pullback.lift_fst ..⟩

def extend (f : T ⟶ X) (hf : f ≫ p = s) : pullback s (spec e) ⟶ pullback p (spec e) :=
  pullback.lift (down e s ≫ f) (cc e s) (by rw [Category.assoc,hf];exact pullback.condition)

theorem extend_over (f : T ⟶ X) (hf : f ≫ p = s) : extend e f hf ≫ cc e p = cc e s :=
  pullback.lift_snd ..

theorem extend_down (f : T ⟶ X) (hf : f ≫ p = s) : extend e f hf ≫ down e p = down e s ≫ f :=
  pullback.lift_fst ..

abbrev send (f : T ⟶ X) (hf : f ≫ p = s) : pointsAt e s ⟶ pointsAt e p :=
  analyticMap (extend e f hf) (extend_over e f hf)

theorem forget_send (f : T ⟶ X) (hf : f ≫ p = s) (v : pointsAt e s) :
    forget e p (send e f hf v) = forget e s v ≫ f := by
  change (morphism v ≫ extend e f hf) ≫ down e p = (morphism v ≫ down e s) ≫ f
  rw [Category.assoc,extend_down,Category.assoc]

theorem send_comp {q : V ⟶ space k} (f : V ⟶ T) (hf : f ≫ s = q)
    (g : T ⟶ X) (hg : g ≫ p = s) (h : (f ≫ g) ≫ p = q) :
    send e (f ≫ g) h = send e f hf ≫ send e g hg := by
  apply TopCat.ext
  intro z
  apply forget_injective e p
  change _ = forget e p (send e g hg (send e f hf z))
  rw [forget_send,forget_send,forget_send,Category.assoc]

theorem extend_square (f : T ⟶ X) (hf : f ≫ p = s) :
    IsPullback (down e s) (extend e f hf) f (down e p) := by
  apply IsPullback.flip
  refine IsPullback.of_right ?_ (extend_down e f hf) (IsPullback.of_hasPullback p (spec e)).flip
  rw [hf]
  have he : extend e f hf ≫ pullback.snd p (spec e) = cc e s := extend_over e f hf
  rw [he]
  exact (IsPullback.of_hasPullback _ _).flip

theorem send_open (f : T ⟶ X) (hf : f ≫ p = s) [IsOpenImmersion f] :
    IsOpenEmbedding (send e f hf) := by
  haveI : IsOpenImmersion (extend e f hf) := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (extend_square e f hf) inferInstance
  exact open_embedding_over _ (extend_over e f hf)

theorem send_range (f : T ⟶ X) (hf : f ≫ p = s) [IsOpenImmersion f] (v : pointsAt e p) :
    v ∈ Set.range (send e f hf) ↔ Set.range (forget e p v) ⊆ Set.range f := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [forget_send]
    rintro _ ⟨w,rfl⟩
    exact ⟨forget e s z w,rfl⟩
  intro H
  let a := IsOpenImmersion.lift f (forget e p v) H
  have ha : a ≫ f = forget e p v := IsOpenImmersion.lift_fac ..
  obtain ⟨z,hz⟩ := forget_onto e s a (by
    rw [← hf,← Category.assoc,ha,forget_over])
  exact ⟨z,forget_injective e p (by rw [forget_send,hz,ha])⟩

end
end ConjectureE.BrauerGeometry.Ordered
