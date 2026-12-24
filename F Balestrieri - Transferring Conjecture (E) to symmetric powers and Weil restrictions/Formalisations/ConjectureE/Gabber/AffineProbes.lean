import ConjectureE.Gabber.AffineKummerCover

/-! # Affine étale probes for twisted modules -/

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

/-- An affine object of the small étale site. -/
structure Probe (X : Scheme.{0}) where
  R : Type
  [ring : CommRing R]
  map : space R ⟶ X
  [et : Etale map]

attribute [instance] Probe.ring Probe.et

namespace Probe

abbrev test (U : Probe X) : X.Etale := MorphismProperty.Over.mk ⊤ U.map U.et

/-- Arrows are oriented in the direction in which sections restrict. -/
structure Map (U V : Probe X) where
  hom : U.R →+* V.R
  comm : spec hom ≫ U.map = V.map

variable {U V W : Probe X}

@[ext] theorem Map.ext {f g : U.Map V} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

def ident (U : Probe X) : U.Map U :=
  ⟨RingHom.id _,by rw [show spec (RingHom.id U.R) = 𝟙 _ from Spec.map_id _,Category.id_comp]⟩

def Map.thenMap (f : U.Map V) (g : V.Map W) : U.Map W :=
  ⟨g.hom.comp f.hom,by rw [← spec_comp,Category.assoc,f.comm,g.comm]⟩

abbrev Map.site (f : U.Map V) : V.test ⟶ U.test :=
  MorphismProperty.Over.homMk (spec f.hom) f.comm

theorem site_ident (U : Probe X) : U.ident.site = 𝟙 U.test :=
  MorphismProperty.Over.Hom.ext (Spec.map_id _)

theorem Map.site_comp (f : U.Map V) (g : V.Map W) :
    (f.thenMap g).site = g.site ≫ f.site :=
  MorphismProperty.Over.Hom.ext (spec_comp _ _).symm

theorem Map.etale (f : U.Map V) : f.hom.Etale :=
  (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom f.hom)).mp
    (etale_arrow f.site)

theorem Map.flat (f : U.Map V) : f.hom.Flat :=
  (HasRingHomProperty.Spec_iff (P := @Flat) (φ := CommRingCat.ofHom f.hom)).mp
    (by haveI := etale_arrow f.site; exact inferInstanceAs (Flat f.site.left))

variable (U : Probe X) (A : Type) [CommRing A] [Algebra U.R A] [Algebra.Etale U.R A]

def refine : Probe X where
  R := A
  map := spec (algebraMap U.R A) ≫ U.map
  et := by haveI := etale_spec U.R A; infer_instance

def inc : U.Map (U.refine A) := ⟨algebraMap U.R A,rfl⟩

variable {U A} [Algebra U.R B] [Algebra.Etale U.R B]

def restrict (f : A →ₐ[U.R] B) : (U.refine A).Map (U.refine B) :=
  ⟨f.toRingHom,by
    change spec f.toRingHom ≫ spec (algebraMap U.R A) ≫ U.map =
      spec (algebraMap U.R B) ≫ U.map
    rw [← Category.assoc,spec_comp]
    exact congrArg (fun u => spec u ≫ U.map) f.comp_algebraMap⟩

theorem inc_restrict (f : A →ₐ[U.R] B) :
    (U.inc A).thenMap (restrict f) = U.inc B := Map.ext f.comp_algebraMap

end Probe

end Twist

end
end ConjectureE.Gabber
