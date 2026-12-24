import ConjectureE.Gabber.LocalArrows
import ConjectureE.Gabber.PresentationMaps
import ConjectureE.Gabber.ProbeScalars

/-! # Twisted modules on the small étale site -/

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
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

/-- A quasi-coherent module twisted by the given resolution representative.
A change of lift by a root of unity acts by the specified power. -/
structure Twisted (z : Representative X n) (W : X.Opens) (r : ℕ) where
  obj : ∀ a : Point z W, ModObj a.R
  map : ∀ {a b : Point z W}, Arrow a b → obj a → obj b
  cart : ∀ {a b : Point z W} (f : Arrow a b), Cartesian f.hom (map f)
  id : ∀ (a : Point z W) (x : obj a), map (Arrow.ident a) x = x
  comp : ∀ {a b c : Point z W} (f : Arrow a b) (g : Arrow b c) (x : obj a),
    map g (map f x) = map (f.trans g) x
  weight : ∀ {a b : Point z W} (f : Arrow a b) (u : Sec (μ X n) b.P.test) (x : obj a),
    map (f.adjust u) x = (b.P.scalar u).val ^ r • map f x

namespace Twisted

variable (F : Twisted z W r)

structure Bundle (m : ℕ) : Prop where
  finite : ∀ a, Module.Finite a.R (F.obj a)
  proj : ∀ a, Module.Projective a.R (F.obj a)
  rank : ∀ a (p : PrimeSpectrum a.R), Module.rankAtStalk (F.obj a) p = m

def restrict (i : V ≤ W) : Twisted z V r where
  obj a := F.obj (a.grow i)
  map f := F.map (f.grow i)
  cart f := F.cart (f.grow i)
  id a x := F.id (a.grow i) x
  comp f g x := F.comp (f.grow i) (g.grow i) x
  weight f u x := F.weight (f.grow i) u x

theorem Bundle.restrict {F : Twisted z W r} {m : ℕ} (h : F.Bundle m) (i : V ≤ W) :
    (F.restrict i).Bundle m :=
  ⟨fun a => h.finite (a.grow i),fun a => h.proj (a.grow i),fun a => h.rank (a.grow i)⟩

theorem independent (hr : n ∣ r) (f g : Arrow a b) (h : f.base = g.base) :
    F.map f = F.map g := by
  obtain ⟨u,rfl,_⟩ := Arrow.difference f g h
  obtain ⟨m,rfl⟩ := hr
  funext x
  have he : (b.P.scalar u).val ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val,Probe.scalar_pow,Units.val_one]
  rw [F.weight,pow_mul,he,one_pow,one_smul]

theorem injective (f : Arrow a b) (hf : f.hom.FaithfullyFlat) :
    Function.Injective (F.map f) := (F.cart f).injective hf

theorem inc_injective (a : Point z W) (A : Type) [CommRing A] [Algebra a.R A]
    [Algebra.Etale a.R A] [Module.FaithfullyFlat a.R A] :
    Function.Injective (F.map (Arrow.inc a A)) :=
  F.injective (Arrow.inc a A) ((RingHom.faithfullyFlat_algebraMap_iff (R := a.R) (S := A)).mpr (inferInstance : Module.FaithfullyFlat a.R A))

/-- The comparison of modules is linear and commutes with every lifted arrow. -/
structure Hom (H : Twisted z W r) where
  app : ∀ a, F.obj a →ₗ[a.R] H.obj a
  natural : ∀ {a b : Point z W} (f : Arrow a b) (x : F.obj a),
    H.map f (app a x) = app b (F.map f x)

structure Iso {s : ℕ} (H : Twisted z W s) where
  app : ∀ a, F.obj a ≃ₗ[a.R] H.obj a
  natural : ∀ {a b : Point z W} (f : Arrow a b) (x : F.obj a),
    H.map f (app a x) = app b (F.map f x)

end Twisted

end Twist

end
end ConjectureE.Gabber
