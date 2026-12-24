import ConjectureE.Gabber.TwistedCokernels
import ConjectureE.Gabber.OverlapLattice

/-! # Bounding a twisted module by an affine lattice -/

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

open scoped TensorProduct
variable {k : Type} [Field k] [Infinite k] (p : X ⟶ space k) [LocallyOfFiniteType p]
variable {m l : ℕ}

omit [Infinite k] in
include p in
theorem Probe.noetherian (U : Probe X) : IsNoetherianRing U.R := by
  let f := Spec.preimage (U.map ≫ p)
  letI : Algebra k U.R := f.hom.toAlgebra
  haveI : Algebra.FiniteType k U.R := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := f)).mp
      (by rw [show Spec.map f = U.map ≫ p from Spec.map_preimage _]; infer_instance))
  exact Algebra.FiniteType.isNoetherianRing k U.R

structure Lattice (F : Twisted z W r) (V : X.Opens) where
  H : Twisted z V r
  m : ℕ
  bundle : H.Bundle m
  iso : (H.restrict (inf_le_right : W ⊓ V ≤ V)).Iso (F.restrict inf_le_left)

namespace Lattice
variable {F : Twisted z W r} (L : Lattice F V) (D : PullOpen W) (E : PullOpen V)

abbrev obstruction := E.push (D.extendIso L.iso).cokernel ⊤

def test : (D.push F ⊤).Hom (L.obstruction D E) :=
  (E.pushHom ⊤ (D.extendIso L.iso).π).comp (E.unit (D.push F ⊤) le_top)

theorem test_zero (a : Point z ⊤) (x : (D.push F ⊤).obj a) :
    (L.test D E).app a x = 0 ↔
      (E.unit (D.push F ⊤) le_top).app a x ∈ LinearMap.range ((D.extendIso L.iso).app (E.pt a)) :=
  (D.extendIso L.iso).π_zero_iff (E.pt a) _

theorem test_on_open (a : Point z ⊤) (h : a.P.Inside W) (x : (D.push F ⊤).obj a) :
    (L.test D E).app a x = 0 :=
  (L.test_zero D E a x).mpr
    (D.extendIso_surj L.iso (E.pt a) (h.restrict (E.inc a.P)) _)

theorem in_range (a : Point z ⊤) (h : a.P.Inside V)
    (x : (D.push F ⊤).obj a) (hx : (L.test D E).app a x = 0) :
    x ∈ LinearMap.range ((D.extendIso L.iso).app (a.move h)) := by
  obtain ⟨y,hy⟩ := (L.test_zero D E a x).mp hx
  let f : Arrow (E.pt a) (a.move h) := (E.back a h).move (E.inside _) h
  refine ⟨L.H.map f y,?_⟩
  rw [← (D.extendIso L.iso).natural,hy]
  change (D.push F ⊤).map (E.back a h) ((D.push F ⊤).map (E.into a) x) = x
  rw [Twisted.comp,E.into_back,Twisted.id]

omit [Infinite k] in
include p in
theorem finite_inside (a : Point z ⊤) (h : a.P.Inside V)
    {M : Type} [AddCommGroup M] [Module a.R M] (u : M →ₗ[a.R] (D.push F ⊤).obj a)
    (hi : Function.Injective u) (hu : ∀ x, (L.test D E).app a (u x) = 0) :
    Module.Finite a.R M := by
  let v : L.H.obj (a.move h) →ₗ[a.R] (D.push F ⊤).obj a :=
    (D.extendIso L.iso).app (a.move h)
  let g := u.codRestrict (LinearMap.range v) (fun x => L.in_range D E a h _ (hu x))
  haveI : IsNoetherianRing a.R := a.P.noetherian p
  haveI : Module.Finite a.R (L.H.obj (a.move h)) := L.bundle.finite (a.move h)
  haveI := Module.Finite.of_surjective v.rangeRestrict (by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩)
  exact Module.Finite.of_injective g (fun _ _ he => hi (congrArg Subtype.val he))

end Lattice

end Twist

end
end ConjectureE.Gabber
