import ConjectureE.Gabber.TaggedArrows

/-! # Presenting local twisted modules by their values on tagged tests -/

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

variable {D : Tags z W}

namespace LocalData
variable (F : LocalData D r)

def family (a : Point z W) : Cech.Family (Tagged.atlas D a) where
  obj s := F.obj (Tagged.tag s)
  map s t f := F.map (Tagged.tag s) (Tagged.tag t) (Tagged.change s t f)
  cart s t f := F.cart _ _ (Tagged.change s t f)
  id s x := by rw [Tagged.change_id,F.id]
  comp s t u f g x := by rw [F.comp,Tagged.change_comp]

abbrev Model (a : Point z W) := (F.family a).Solution

theorem exists_model (a : Point z W) : Nonempty (F.Model a) := by
  obtain ⟨S,_,_,_,_,⟨s⟩⟩ := Tagged.cover D a
  exact (F.family a).solve (S := S) s

variable {F}

def valAt (E : F.Model a) (f : Arrow a b) (t : D.Tag b) : E.obj → F.obj t := by
  letI := f.hom.toAlgebra
  exact E.inc (A := b.R) (Tagged.mkArrow f t)

theorem valAt_cart (E : F.Model a) (f : Arrow a b) (t : D.Tag b) :
    Cartesian f.hom (valAt E f t) := by
  letI := f.hom.toAlgebra
  exact E.cart (A := b.R) (Tagged.mkArrow f t)

theorem valAt_nat (E : F.Model a) (f : Arrow a b) (g : Arrow b c)
    (s : D.Tag b) (t : D.Tag c) (x : E.obj) :
    F.map s t g (valAt E f s x) = valAt E (f.trans g) t x := by
  letI := f.hom.toAlgebra
  letI := (f.trans g).hom.toAlgebra
  let u : b.R →ₐ[a.R] c.R := { g.hom with commutes' := fun _ => rfl }
  have e : (Tagged.mkArrow f s).change (Tagged.mkArrow (f.trans g) t) u = g :=
    Arrow.between_unique f g
  have he := E.natural (Tagged.mkArrow f s) (Tagged.mkArrow (f.trans g) t) u x
  change F.map s t ((Tagged.mkArrow f s).change (Tagged.mkArrow (f.trans g) t) u)
    (valAt E f s x) = valAt E (f.trans g) t x at he
  rwa [e] at he

theorem valAt_injective (E : F.Model a) (f : Arrow a b) (s : D.Tag b)
    (hf : f.hom.FaithfullyFlat) : Function.Injective (valAt E f s) :=
  (valAt_cart E f s).injective hf

theorem valAt_ext (E : F.Model a) {x y : E.obj}
    (h : ∀ {b : Point z W} (f : Arrow a b) (s : D.Tag b),
      valAt E f s x = valAt E f s y) : x = y := by
  obtain ⟨A,_,_,_,_,⟨s⟩⟩ := D.cover a
  exact valAt_injective E (Arrow.inc a A) s
    ((RingHom.faithfullyFlat_algebraMap_iff (R := a.R) (S := A)).mpr inferInstance) (h _ _)

end LocalData

end Twist

end
end ConjectureE.Gabber
