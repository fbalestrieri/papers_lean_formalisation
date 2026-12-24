import ConjectureE.Gabber.ExtendTwist
import ConjectureE.Gabber.CartesianUnits

/-! # Agreement and rank of the extended twisted module -/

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

/-- Local comparison isomorphisms with the twisted module on every test. -/
structure Realized (H : Twisted z W r) where
  iso : ∀ {a : Point z W} (s : D.Tag a), H.obj a ≃ₗ[a.R] F.obj s
  natural : ∀ {a b : Point z W} (s : D.Tag a) (t : D.Tag b) (f : Arrow a b) (x : H.obj a),
    F.map s t f (iso s x) = iso t (H.map f x)

structure Bundle (m : ℕ) : Prop where
  finite : ∀ {a : Point z W} (s : D.Tag a), Module.Finite a.R (F.obj s)
  proj : ∀ {a : Point z W} (s : D.Tag a), Module.Projective a.R (F.obj s)
  rank : ∀ {a : Point z W} (s : D.Tag a) (p : PrimeSpectrum a.R),
    Module.rankAtStalk (F.obj s) p = m

variable {F} (E : ∀ a, F.Model a)

def realized : F.Realized (extend E) where
  iso {a} s := (valAt_cart (E a) (Arrow.ident a) s).idEquiv
  natural {a b} s t f x := by
    change F.map s t f (valAt (E a) (Arrow.ident a) s x) =
      valAt (E b) (Arrow.ident b) t (mapTo E f x)
    rw [valAt_nat,mapTo_val,Arrow.ident_trans,Arrow.trans_ident]

variable {m : ℕ}

theorem extend_bundle (hb : F.Bundle m) : (extend E).Bundle m := by
  have H (a : Point z W) : Module.Finite a.R (E a).obj ∧ Module.Projective a.R (E a).obj ∧
      ∀ p : PrimeSpectrum a.R, Module.rankAtStalk (E a).obj p = m := by
    obtain ⟨S,_,_,_,_,⟨t⟩⟩ := D.cover a
    have hc := valAt_cart (E a) (Arrow.inc a S) t
    have hf : (Arrow.inc a S).hom.FaithfullyFlat :=
      (RingHom.faithfullyFlat_algebraMap_iff (R := a.R) (S := S)).mpr inferInstance
    haveI := hb.finite t
    haveI := hb.proj t
    exact ⟨hc.finite hf,hc.projective hf,hc.rank_of_cover hf (hb.rank t)⟩
  exact ⟨fun a => (H a).1,fun a => (H a).2.1,fun a => (H a).2.2⟩

theorem Bundle.realize (hb : F.Bundle m) :
    ∃ H : Twisted z W r, H.Bundle m ∧ Nonempty (F.Realized H) := by
  let L := fun a => Classical.choice (F.exists_model a)
  exact ⟨extend L,extend_bundle L hb,⟨realized L⟩⟩

end LocalData

end Twist

end
end ConjectureE.Gabber
