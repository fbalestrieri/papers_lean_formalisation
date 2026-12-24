import ConjectureE.Gabber.LocalBundles

/-! # Trivialisations of local primitives over a fixed open -/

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

def Point.toOpen (a : Point z W) : a.P.test ⟶ openTest W := by
  have he : Set.range a.P.map ⊆ Set.range W.ι := by
    rw [W.range_ι]
    rintro _ ⟨x,rfl⟩
    exact a.inside x
  exact MorphismProperty.Over.homMk (IsOpenImmersion.lift W.ι a.P.map he)
    (IsOpenImmersion.lift_fac ..)

structure Primitive (z : Representative X n) (W : X.Opens) where
  y : Sec (one (μ X n)) (openTest W)
  eqn : atTest (last _) _ y = value z (openTest W)

namespace Primitive

theorem of_vanish (z : Representative X n) (W : X.Opens)
    (h : rootsPullback W.ι n 2 (classOf.{0} z) = 0) : Nonempty (Primitive z W) := by
  obtain ⟨y,e⟩ := SliceTest.lift_second (openTest W) z h
  exact ⟨y,e⟩

variable (p : Primitive z W)

def atPoint (a : Point z W) : Sec (one (μ X n)) a.P.test :=
  res _ a.toOpen p.y

theorem atPoint_res (a b : Point z W) (f : a.P.Map b.P) :
    res _ f.site (p.atPoint a) = p.atPoint b := by
  rw [atPoint,res_comp,over_open (f.site ≫ a.toOpen) b.toOpen]
  rfl

structure Frame (a : Point z W) : Type 1 where
  v : Sec (mid (μ X n)) a.P.test
  eqn : atTest (step _) _ v = p.atPoint a - a.prim

def carry (s : p.Frame a) (f : Arrow a b) : p.Frame b where
  v := res _ f.base.site s.v + f.lift
  eqn := by rw [map_add,natural,s.eqn,f.eqn,map_sub,p.atPoint_res]; abel

theorem frames (a : Point z W) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra a.R S) (_ : Algebra.Etale a.R S)
      (_ : Module.FaithfullyFlat a.R S), Nonempty (p.Frame (a.refine S)) := by
  obtain ⟨S,_,_,_,_,v,hv⟩ := a.P.lift_step (μ X n) (p.atPoint a - a.prim)
    (by rw [atPoint,map_sub,natural,p.eqn,res_value,a.eqn,sub_self])
  refine ⟨S,_,_,inferInstance,inferInstance,⟨v,?_⟩⟩
  rw [map_sub] at hv
  rw [← p.atPoint_res a (a.refine S) (a.P.inc S)]
  exact hv

def tags : Tags z W where
  Tag := p.Frame
  refine a S _ _ _ t := ⟨p.carry t (Arrow.inc a S)⟩
  cover := p.frames

end Primitive

end Twist

end
end ConjectureE.Gabber
