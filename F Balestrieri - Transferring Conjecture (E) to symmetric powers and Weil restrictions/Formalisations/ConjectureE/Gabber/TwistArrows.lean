import ConjectureE.Gabber.ProbeRefinement

/-! # Local primitives of a degree-two Kummer class and their arrows -/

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
variable {S T A B : Type} [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

abbrev Representative (X : Scheme.{0}) (n : ℕ) := integers X ⟶ two (μ X n)

def Probe.Inside (U : Probe X) (W : X.Opens) : Prop := ∀ t, U.map t ∈ W

theorem Probe.Inside.restrict {U V : Probe X} {W : X.Opens} (h : U.Inside W)
    (f : U.Map V) : V.Inside W := by
  intro t
  rw [← f.comm]
  exact h _

/-- An affine test equipped with a local primitive of the chosen cocycle. -/
structure Point (z : Representative X n) (W : X.Opens) where
  P : Probe X
  inside : P.Inside W
  prim : Sec (one (μ X n)) P.test
  eqn : atTest (last _) _ prim = value z P.test

variable {z : Representative X n} {W : X.Opens}

namespace Point

abbrev R (a : Point z W) := a.P.R

def along (a : Point z W) {U : Probe X} (f : a.P.Map U) : Point z W where
  P := U
  inside := Probe.Inside.restrict a.inside f
  prim := res _ f.site a.prim
  eqn := by rw [natural,a.eqn,res_value]

abbrev refine (a : Point z W) (S : Type) [CommRing S] [Algebra a.R S]
    [Algebra.Etale a.R S] := a.along (a.P.inc S)

def grow {V : X.Opens} (a : Point z W) (i : W ≤ V) : Point z V :=
  ⟨a.P,fun t => i (a.inside t),a.prim,a.eqn⟩

end Point

/-- The extra datum of an arrow is a primitive for the difference of the
two local primitives. Its ambiguity is a section of the roots of unity. -/
structure Arrow (a b : Point z W) where
  base : a.P.Map b.P
  lift : Sec (mid (μ X n)) b.P.test
  eqn : atTest (step _) _ lift = res _ base.site a.prim - b.prim

variable {a b c d : Point z W}

namespace Arrow

abbrev hom (f : Arrow a b) : a.R →+* b.R := f.base.hom

@[ext] theorem ext {f g : Arrow a b} (e : f.base = g.base) (h : f.lift = g.lift) :
    f = g := by cases f; cases g; congr

def ident (a : Point z W) : Arrow a a where
  base := a.P.ident
  lift := 0
  eqn := by rw [map_zero,Probe.site_ident,res_id,sub_self]

def trans (f : Arrow a b) (g : Arrow b c) : Arrow a c where
  base := f.base.thenMap g.base
  lift := res _ g.base.site f.lift + g.lift
  eqn := by rw [map_add,natural,f.eqn,g.eqn,map_sub,res_comp,Probe.Map.site_comp]; abel

def along (a : Point z W) {U : Probe X} (f : a.P.Map U) : Arrow a (a.along f) where
  base := f
  lift := 0
  eqn := by rw [map_zero]; exact (sub_self _).symm

def adjust (f : Arrow a b) (u : Sec (μ X n) b.P.test) : Arrow a b where
  base := f.base
  lift := f.lift + atTest (Injective.ι _) _ u
  eqn := by rw [map_add,step_zero,add_zero,f.eqn]

def grow {V : X.Opens} (f : Arrow a b) (i : W ≤ V) : Arrow (a.grow i) (b.grow i) :=
  ⟨f.base,f.lift,f.eqn⟩

theorem difference (f g : Arrow a b) (h : f.base = g.base) :
    ∃! u, f.adjust u = g := by
  have he : atTest (step _) _ (g.lift - f.lift) = 0 := by
    rw [map_sub,g.eqn,f.eqn,h,sub_self]
  obtain ⟨u,hu⟩ := step_exact _ _ he
  refine ⟨u,ext h (by simp only [adjust,hu]; abel),?_⟩
  intro v hv
  apply atTest_injective (Injective.ι _) _
  rw [hu,← hv]
  change _ = (f.lift + _) - f.lift
  abel

theorem trans_adjust (f : Arrow a b) (g : Arrow b c) (u : Sec (μ X n) c.P.test) :
    f.trans (g.adjust u) = (f.trans g).adjust u := by
  refine ext rfl ?_
  exact (add_assoc _ _ _).symm

theorem adjust_trans (f : Arrow a b) (g : Arrow b c) (u : Sec (μ X n) b.P.test) :
    (f.adjust u).trans g = (f.trans g).adjust (res _ g.base.site u) := by
  refine ext rfl ?_
  simp only [trans,adjust,map_add,natural]
  abel

theorem assoc (f : Arrow a b) (g : Arrow b c) (i : Arrow c d) :
    (f.trans g).trans i = f.trans (g.trans i) := by
  refine ext rfl ?_
  simp only [trans,map_add,res_comp,Probe.Map.site_comp,add_assoc]

end Arrow

end Twist

end
end ConjectureE.Gabber
