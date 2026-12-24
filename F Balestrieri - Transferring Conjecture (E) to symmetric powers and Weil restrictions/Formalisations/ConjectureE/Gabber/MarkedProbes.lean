import ConjectureE.Gabber.UnderlyingMaps

/-! # The marked affine étale tests above a probe -/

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

/-- The different possible primitives on a probe above an affine test. -/
structure Mark (z : Representative X n) (U : Probe X) (A : Type) [CommRing A]
    [Algebra U.R A] : Type 1 where
  map : space A ⟶ X
  [et : Etale map]
  eqMap : spec (algebraMap U.R A) ≫ U.map = map
  prim : Sec (one (μ X n)) (Probe.mk A map).test
  eqn : atTest (last _) _ prim = value z (Probe.mk A map).test

attribute [instance] Mark.et

namespace Mark
variable {U : Probe X} [Algebra U.R A] [Algebra U.R B]

abbrev probe (m : Mark z U A) : Probe X := ⟨A,m.map⟩
def inc (m : Mark z U A) : U.Map m.probe := ⟨algebraMap U.R A,m.eqMap⟩

def pt (m : Mark z U A) (h : U.Inside W) : Point z W :=
  ⟨m.probe,Probe.Inside.restrict h m.inc,m.prim,m.eqn⟩

def change (m : Mark z U A) (l : Mark z U B) (f : A →ₐ[U.R] B) :
    m.probe.Map l.probe where
  hom := f.toRingHom
  comm := by
    change spec f.toRingHom ≫ m.map = l.map
    rw [← m.eqMap,← l.eqMap,← Category.assoc,spec_comp]
    exact congrArg (fun u => spec u ≫ U.map) f.comp_algebraMap

theorem inc_change (m : Mark z U A) (l : Mark z U B) (f : A →ₐ[U.R] B) :
    m.inc.thenMap (m.change l f) = l.inc := Probe.Map.ext f.comp_algebraMap

def next (m : Mark z U A) (B : Type) [CommRing B] [Algebra U.R B] [Algebra A B]
    [IsScalarTower U.R A B] [Algebra.Etale A B] : Mark z U B where
  map := spec (algebraMap A B) ≫ m.map
  et := by haveI := etale_spec A B; infer_instance
  eqMap := by rw [← m.eqMap,← Category.assoc,spec_comp,← IsScalarTower.algebraMap_eq]
  prim := res _ (m.probe.inc B).site m.prim
  eqn := by
    exact (natural _ (m.probe.inc B).site m.prim).trans
      ((congrArg (res _ _) m.eqn).trans (res_value _ _))

def atlas (z : Representative X n) (U : Probe X) : Cech.Atlas U.R where
  Mark A := Mark z U A
  refine := fun {_ B} _ _ _ _ _ _ _ a => ⟨a.next B⟩

theorem cover (z : Representative X n) (U : Probe X) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra U.R S) (_ : Algebra.Etale U.R S)
      (_ : Module.FaithfullyFlat U.R S), Nonempty (Mark z U S) := by
  obtain ⟨S,_,_,_,_,y,e⟩ := U.point z
  exact ⟨S,_,_,inferInstance,inferInstance,⟨(U.refine S).map,rfl,y,e⟩⟩

end Mark

def Twisted.family (F : Twisted z W r) (hr : n ∣ r) (U : Probe X) (h : U.Inside W) :
    Cech.Family (Mark.atlas z U) where
  obj m := F.obj (Mark.pt m h)
  map m l f := F.baseMap hr (Mark.pt m h) (Mark.pt l h) (Mark.change m l f)
  cart m l f := F.baseMap_cart hr (Mark.pt m h) (Mark.pt l h) (Mark.change m l f)
  id m x := by
    change F.baseMap hr (Mark.pt m h) (Mark.pt m h) (Arrow.ident _).base x = _
    rw [F.baseMap_arrow,F.id]
  comp m l t f g x := F.baseMap_comp hr (Mark.pt m h) (Mark.pt l h) (Mark.pt t h)
    (Mark.change m l f) (Mark.change l t g) x

end Twist

end
end ConjectureE.Gabber
