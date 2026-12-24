import ConjectureE.Gabber.OpenDirectImage

/-! # Morphisms and kernels of twisted quasi-coherent modules -/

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

def Hom.comp (g : H.Hom J) (f : F.Hom H) : F.Hom J where
  app a := (g.app a).comp (f.app a)
  natural i x := by simp only [LinearMap.comp_apply,g.natural,f.natural]

def Hom.restrict (f : F.Hom H) (i : V ≤ W) : (F.restrict i).Hom (H.restrict i) where
  app a := f.app (a.grow i)
  natural g x := f.natural (g.grow i) x

def Hom.iso (f : F.Hom H) (h : ∀ a, Function.Bijective (f.app a)) : F.Iso H where
  app a := LinearEquiv.ofBijective (f.app a) (h a)
  natural := f.natural

def Iso.hom (e : F.Iso H) : F.Hom H where
  app a := (e.app a).toLinearMap
  natural := e.natural

variable (f : F.Hom H)

def Hom.kernel : Twisted z W r where
  obj a := mods a.R (LinearMap.ker (f.app a))
  map {a b} i x := ⟨F.map i x.val,by
    rw [LinearMap.mem_ker,← f.natural,LinearMap.mem_ker.mp x.property,(H.cart i).lin.zero]⟩
  cart {a b} i := (F.cart i).kernel (H.cart i) i.base.flat (f.app a) (f.app b)
    (fun x => (f.natural i x).symm) _ (fun _ => rfl)
  id _ x := Subtype.ext (F.id _ x.val)
  comp i j x := Subtype.ext (F.comp i j x.val)
  weight i u x := Subtype.ext (F.weight i u x.val)

def Hom.ι : f.kernel.Hom F where
  app a := (LinearMap.ker (f.app a)).subtype
  natural _ _ := rfl

theorem Hom.ι_bijective (a : Point z W) (h : ∀ x, f.app a x = 0) :
    Function.Bijective (f.ι.app a) :=
  ⟨Subtype.val_injective,fun x => ⟨⟨x,h x⟩,rfl⟩⟩

theorem Hom.kernel_iso (i : V ≤ W) (h : ∀ a : Point z V, ∀ x, f.app (a.grow i) x = 0) :
    Nonempty ((f.kernel.restrict i).Iso (F.restrict i)) :=
  ⟨(f.ι.restrict i).iso fun a => f.ι_bijective _ (h a)⟩

end Twisted

end Twist

end
end ConjectureE.Gabber
