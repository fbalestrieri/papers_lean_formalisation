import ConjectureE.Gabber.MarkedProbes
import ConjectureE.Gabber.CartesianRank

/-! # Ordinary modules underlying twists of weight zero -/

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
variable (F : Twisted z W r)

/-- Presentation by an ordinary module on an affine test, including all
its comparison maps to local primitives. -/
structure Ordinary (U : Probe X) where
  obj : ModObj U.R
  inc : ∀ (a : Point z W), U.Map a.P → obj → F.obj a
  cart : ∀ (a : Point z W) (f : U.Map a.P), Cartesian f.hom (inc a f)
  natural : ∀ {a b : Point z W} (f : U.Map a.P) (i : Arrow a b) (x : obj),
    F.map i (inc a f x) = inc b (f.thenMap i.base) x

variable {F} {U : Probe X} {hr : n ∣ r} {h : U.Inside W}

def marking (a : Point z W) (f : U.Map a.P) :
    letI := f.hom.toAlgebra
    Mark z U a.R := by
  letI := f.hom.toAlgebra
  exact ⟨a.P.map,f.comm,a.prim,a.eqn⟩

def compare (E : (F.family hr U h).Solution) (a : Point z W) (f : U.Map a.P) :
    E.obj → F.obj a := by
  letI := f.hom.toAlgebra
  exact E.inc (A := a.R) (marking a f)

theorem compare_cart (E : (F.family hr U h).Solution) (a : Point z W) (f : U.Map a.P) :
    Cartesian f.hom (compare E a f) := by
  letI := f.hom.toAlgebra
  exact E.cart (A := a.R) (marking a f)

theorem compare_nat (E : (F.family hr U h).Solution) (f : U.Map a.P)
    (i : Arrow a b) (x : E.obj) :
    F.map i (compare E a f x) = compare E b (f.thenMap i.base) x := by
  letI := f.hom.toAlgebra
  letI := (f.thenMap i.base).hom.toAlgebra
  let g : a.R →ₐ[U.R] b.R := { i.hom with commutes' := fun _ => rfl }
  rw [← F.baseMap_arrow hr i]
  exact E.natural (marking a f) (marking b (f.thenMap i.base)) g x

theorem ordinary (F : Twisted z W r) (hr : n ∣ r) (U : Probe X) (h : U.Inside W) :
    Nonempty (F.Ordinary U) := by
  obtain ⟨S,_,_,_,_,⟨s⟩⟩ := Mark.cover z U
  obtain ⟨E⟩ := (F.family hr U h).solve (S := S) s
  exact ⟨E.obj,compare E,compare_cart E,compare_nat E⟩

theorem Ordinary.bundle {m : ℕ} (E : F.Ordinary U) (h : U.Inside W) (hb : F.Bundle m) :
    Module.Finite U.R E.obj ∧ Module.Projective U.R E.obj ∧
      ∀ p : PrimeSpectrum U.R, Module.rankAtStalk E.obj p = m := by
  obtain ⟨S,_,_,_,_,⟨s⟩⟩ := Mark.cover z U
  haveI := hb.finite (s.pt h)
  haveI := hb.proj (s.pt h)
  have hc := E.cart (s.pt h) s.inc
  have hf : s.inc.hom.FaithfullyFlat :=
    (RingHom.faithfullyFlat_algebraMap_iff (R := U.R) (S := S)).mpr inferInstance
  exact ⟨hc.finite hf,hc.projective hf,hc.rank_of_cover hf (hb.rank (s.pt h))⟩

end Twisted

end Twist

end
end ConjectureE.Gabber
