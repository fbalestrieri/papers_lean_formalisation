import ConjectureE.Gabber.AffineTwistedBundle

/-! # Restricting an affine étale probe to an affine open -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

variable {P Q L : Probe X}

/-- A choice of affine coordinates on each inverse image of an open. -/
structure PullOpen (W : X.Opens) where
  obj : Probe X → Probe X
  inc : ∀ P : Probe X, P.Map (obj P)
  [imm : ∀ P : Probe X, IsOpenImmersion (spec (inc P).hom)]
  range_eq : ∀ P : Probe X, Set.range (spec (inc P).hom) = P.map ⁻¹' (W : Set X)

attribute [instance] PullOpen.imm

namespace PullOpen

def affine (p : X ⟶ space R) [IsSeparated p] (hw : IsAffineOpen W) : PullOpen W := by
  have h (P : Probe X) : IsAffineOpen (P.map ⁻¹ᵁ W) := by
    haveI : IsAffineHom (P.map ≫ p) := isAffineHom_of_isAffine _
    haveI := IsAffineHom.of_comp P.map p
    exact hw.preimage _
  let f (P : Probe X) := Spec.preimage (h P).fromSpec
  have e (P : Probe X) : spec (f P).hom = (h P).fromSpec := Spec.map_preimage _
  refine {
    obj := fun P => ⟨_,(h P).fromSpec ≫ P.map⟩
    inc := fun P => ⟨(f P).hom,by rw [e]⟩
    imm := fun P => ?_
    range_eq := fun P => ?_ }
  · rw [e]; infer_instance
  · rw [e]; exact (h P).range_fromSpec

variable (D : PullOpen W)

theorem inside (P : Probe X) : (D.obj P).Inside W := by
  intro t
  rw [← (D.inc P).comm,Scheme.Hom.comp_apply]
  exact (show spec (D.inc P).hom t ∈ P.map ⁻¹' (W : Set X) by
    rw [← D.range_eq]; exact ⟨t,rfl⟩)

theorem lift_range (f : P.Map Q) (h : Q.Inside W) :
    Set.range (spec f.hom) ⊆ Set.range (spec (D.inc P).hom) := by
  rw [D.range_eq]
  rintro _ ⟨t,rfl⟩
  change P.map ((spec f.hom) t) ∈ W
  rw [← Scheme.Hom.comp_apply,f.comm]
  exact h t

def lift (f : P.Map Q) (h : Q.Inside W) : (D.obj P).Map Q := by
  let l := IsOpenImmersion.lift (spec (D.inc P).hom) (spec f.hom) (D.lift_range f h)
  let u := Spec.preimage l
  refine ⟨u.hom,?_⟩
  rw [show spec u.hom = l from Spec.map_preimage _,← (D.inc P).comm,
    ← Category.assoc,show l ≫ spec (D.inc P).hom = spec f.hom from
      IsOpenImmersion.lift_fac ..,f.comm]

theorem inc_lift (f : P.Map Q) (h : Q.Inside W) : (D.inc P).thenMap (D.lift f h) = f := by
  apply Probe.Map.ext
  have e : CommRingCat.ofHom ((D.lift f h).hom.comp (D.inc P).hom) = CommRingCat.ofHom f.hom := by
    apply Spec.map_injective
    change spec ((D.lift f h).hom.comp (D.inc P).hom) = spec f.hom
    rw [← spec_comp,show spec (D.lift f h).hom = IsOpenImmersion.lift (spec (D.inc P).hom)
      (spec f.hom) (D.lift_range f h) from Spec.map_preimage _]
    exact IsOpenImmersion.lift_fac ..
  exact congrArg CommRingCat.Hom.hom e

theorem cancel {f g : (D.obj P).Map Q} (h : (D.inc P).thenMap f = (D.inc P).thenMap g) :
    f = g := by
  have e : CommRingCat.ofHom f.hom = CommRingCat.ofHom g.hom := by
    apply Spec.map_injective
    apply (cancel_mono (spec (D.inc P).hom)).mp
    change spec f.hom ≫ _ = spec g.hom ≫ _
    rw [spec_comp,spec_comp]
    exact congrArg spec (congrArg Probe.Map.hom h)
  exact Probe.Map.ext (congrArg CommRingCat.Hom.hom e)

def map (f : P.Map Q) : (D.obj P).Map (D.obj Q) :=
  D.lift (f.thenMap (D.inc Q)) (D.inside Q)

theorem natural (f : P.Map Q) : (D.inc P).thenMap (D.map f) = f.thenMap (D.inc Q) :=
  D.inc_lift _ _

theorem square (f : P.Map Q) :
    IsPullback (spec (D.map f).hom) (spec (D.inc Q).hom) (spec (D.inc P).hom) (spec f.hom) := by
  apply IsOpenImmersion.isPullback
  · rw [spec_comp,spec_comp]
    exact congrArg spec (congrArg Probe.Map.hom (D.natural f).symm)
  · apply TopologicalSpace.Opens.ext
    change (spec f.hom) ⁻¹' Set.range (spec (D.inc P).hom) = Set.range (spec (D.inc Q).hom)
    rw [D.range_eq,D.range_eq,← f.comm]
    rfl

end PullOpen

end Twist

end
end ConjectureE.Gabber
