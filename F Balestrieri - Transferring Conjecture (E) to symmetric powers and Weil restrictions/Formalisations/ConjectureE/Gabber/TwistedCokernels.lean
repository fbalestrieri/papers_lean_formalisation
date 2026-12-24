import ConjectureE.Gabber.OpenDirectImage
import ConjectureE.Gabber.CartesianCokernel

/-! # Cokernels and products of twisted quasi-coherent modules -/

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

namespace Twisted
variable {F H J : Twisted z W r} {m : ℕ}

namespace Hom
variable (f : F.Hom H)

abbrev residue (a : Point z W) := H.obj a ⧸ LinearMap.range (f.app a)

abbrev resMap (a : Point z W) := (LinearMap.range (f.app a)).mkQ

theorem on_quotient (i : Arrow a b) :
    ∃ w : f.residue a → f.residue b, Cartesian i.hom w ∧
      ∀ x, w (f.resMap a x) = f.resMap b (H.map i x) :=
  (F.cart i).cokernel (H.cart i) (f.app a) (f.app b) (fun x => (f.natural i x).symm)

def quotientMap (i : Arrow a b) := (f.on_quotient i).choose

theorem quotient_apply (i : Arrow a b) (x : H.obj a) :
    f.quotientMap i (f.resMap a x) = f.resMap b (H.map i x) :=
  (f.on_quotient i).choose_spec.2 x

def cokernel : Twisted z W r where
  obj a := mods a.R (f.residue a)
  map i := f.quotientMap i
  cart i := (f.on_quotient i).choose_spec.1
  id a x := by
    obtain ⟨x,rfl⟩ := (LinearMap.range (f.app a)).mkQ_surjective x
    rw [f.quotient_apply,H.id]
  comp {a _ _} i j x := by
    obtain ⟨x,rfl⟩ := (LinearMap.range (f.app a)).mkQ_surjective x
    rw [f.quotient_apply,f.quotient_apply,f.quotient_apply,H.comp]
  weight {a _} i u x := by
    obtain ⟨x,rfl⟩ := (LinearMap.range (f.app a)).mkQ_surjective x
    rw [f.quotient_apply,f.quotient_apply,H.weight,map_smul]

def π : H.Hom f.cokernel where
  app a := f.resMap a
  natural := f.quotient_apply

theorem π_zero_iff (a : Point z W) (x : H.obj a) :
    f.π.app a x = 0 ↔ x ∈ LinearMap.range (f.app a) :=
  Submodule.Quotient.mk_eq_zero _

end Hom

variable {ι : Type} [Finite ι] (E : ι → Twisted z W r)

def product : Twisted z W r where
  obj a := mods a.R (∀ i, (E i).obj a)
  map f x i := (E i).map f (x i)
  cart {a b} f := Cartesian.family (M := fun i => (E i).obj a)
    (N := fun i => (E i).obj b) (u := fun i => (E i).map f) (fun i => (E i).cart f)
  id _ x := funext fun i => (E i).id _ (x i)
  comp f g x := funext fun i => (E i).comp f g (x i)
  weight f u x := funext fun i => (E i).weight f u (x i)

def toProduct (f : ∀ i, F.Hom (E i)) : F.Hom (product E) where
  app a := LinearMap.pi fun i => (f i).app a
  natural g x := funext fun i => (f i).natural g x

end Twisted

end Twist

end
end ConjectureE.Gabber
