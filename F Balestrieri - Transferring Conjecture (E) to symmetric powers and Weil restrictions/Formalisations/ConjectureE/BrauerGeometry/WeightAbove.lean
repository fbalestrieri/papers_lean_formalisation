import ConjectureE.Gabber.LocalArrows

/-! # Lifting base-change diagrams to affine étale probes -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight
open SheafLift SheafLift.RootTrace Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n : ℕ}
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

namespace Refine

theorem site_of {P Q : Probe X} (i : Q.test ⟶ P.test) :
    ∃ b : P.Map Q, b.site = i := by
  let r := (Spec.preimage i.left).hom
  have hr : spec r = i.left := Spec.map_preimage _
  exact ⟨⟨r,by rw [hr];exact MorphismProperty.Over.w i⟩,MorphismProperty.Over.Hom.ext hr⟩

theorem site_injective {P Q : Probe X} {g h : P.Map Q} (e : g.site = h.site) : g = h := by
  apply Probe.Map.ext
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective (congrArg (fun i => i.left) e))

theorem overlap {T D : Scheme.{0}} (g : T ⟶ D) (s : Z ⟶ D) [Etale s]
    (x : T) (h : g x ∈ Set.range s) :
    ∃ (R : CommRingCat.{0}) (a : Spec R ⟶ T) (_ : Etale a) (b : Spec R ⟶ Z)
      (w : Spec R), a w = x ∧ a ≫ g = b ≫ s := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,hx,_⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback g s) x y hy.symm
  obtain ⟨R,i,hi,w,hw⟩ := Scheme.exists_Spec_apply_eq z
  exact ⟨R,i ≫ pullback.fst g s,inferInstance,i ≫ pullback.snd g s,w,
    by rw [Scheme.Hom.comp_apply,hw,hx],by rw [Category.assoc,Category.assoc,pullback.condition]⟩

theorem above {T : Y.Etale} (p : Z ⟶ X) (m : T.left ⟶ Z) (e : m ≫ p = T.hom ≫ f)
    (a : Point z ⊤) (s : space a.R ⟶ Z) [Etale s] (se : s ≫ p = a.P.map)
    (x : T.left) (hs : m x ∈ Set.range s) :
    ∃ (U : Probe Y) (v : U.test ⟶ T) (r : a.R →+* U.R) (w : space U.R),
      v.left w = x ∧ spec r ≫ a.P.map = U.map ≫ f ∧ spec r ≫ s = v.left ≫ m := by
  obtain ⟨R,i,hi,b,w,hw,h⟩ := overlap m s x hs
  haveI := T.prop
  let U : Probe Y := ⟨R,i ≫ T.hom⟩
  let v : U.test ⟶ T := MorphismProperty.Over.homMk i rfl
  let r : a.R →+* U.R := (Spec.preimage b).hom
  have hr : spec r = b := Spec.map_preimage _
  refine ⟨U,v,r,w,hw,?_,by rw [hr];exact h.symm⟩
  rw [hr,← se,← Category.assoc,← h,Category.assoc,e]
  exact (Category.assoc ..).symm

theorem lift_point (z : Representative X n) (p : Z ⟶ X) [Etale p] (x : Z) :
    ∃ (a : Point z ⊤) (s : space a.R ⟶ Z) (_ : Etale s),
      s ≫ p = a.P.map ∧ x ∈ Set.range s := by
  obtain ⟨R,i,hi,w,hw⟩ := Scheme.exists_Spec_apply_eq x
  let U : Probe X := ⟨R,i ≫ p⟩
  obtain ⟨S,_,_,_,_,y,e⟩ := U.point z
  let a : Point z ⊤ := ⟨U.refine S,fun _ => trivial,y,e⟩
  haveI := etale_spec U.R S
  have ff := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
    (RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat U.R S))).2
  obtain ⟨t,ht⟩ := ff w
  exact ⟨a,spec (algebraMap U.R S) ≫ i,inferInstance,Category.assoc ..,t,
    (congrArg i ht).trans hw⟩

end Refine

end
end ConjectureE.Gabber.Twist.Weight
