import ConjectureE.Gabber.TwistArrows

/-! # Existence of local objects and local arrows after étale refinement -/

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

theorem Probe.point (U : Probe X) (z : Representative X n) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra U.R S) (_ : Algebra.Etale U.R S)
      (_ : Module.FaithfullyFlat U.R S) (y : Sec (one (μ X n)) (U.refine S).test),
      atTest (last _) _ y = value z (U.refine S).test := by
  obtain ⟨S,_,_,_,_,y,e⟩ := U.lift (last (μ X n)) (value z U.test)
  exact ⟨S,_,_,_,inferInstance,y,e.trans (res_value _ _)⟩

namespace Arrow

abbrev inc (a : Point z W) (A : Type) [CommRing A] [Algebra a.R A] [Algebra.Etale a.R A] :
    Arrow a (a.refine A) := along a (a.P.inc A)

theorem local_arrow (a b : Point z W) (f : a.P.Map b.P) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra b.R S) (_ : Algebra.Etale b.R S)
      (_ : Module.FaithfullyFlat b.R S) (g : Arrow a (b.refine S)),
      g.base = f.thenMap (b.P.inc S) := by
  obtain ⟨S,_,_,_,_,y,e⟩ := b.P.lift_step (μ X n) (res _ f.site a.prim - b.prim)
    (by rw [map_sub,natural,a.eqn,b.eqn,res_value,sub_self])
  refine ⟨S,_,_,_,inferInstance,⟨f.thenMap (b.P.inc S),y,?_⟩,rfl⟩
  rw [map_sub,res_comp,← Probe.Map.site_comp] at e
  exact e

/-- The arrow between two pullbacks using the same primitive. -/
def via (a : Point z W) {U V : Probe X} (f : a.P.Map U) (g : a.P.Map V) (h : U.Map V)
    (e : f.thenMap h = g) : Arrow (a.along f) (a.along g) where
  base := h
  lift := 0
  eqn := by
    change atTest _ _ 0 = res _ h.site (res _ f.site a.prim) - res _ g.site a.prim
    rw [map_zero,res_comp,← Probe.Map.site_comp,e,sub_self]

theorem along_via (a : Point z W) {U V : Probe X} (f : a.P.Map U) (g : a.P.Map V)
    (h : U.Map V) (e : f.thenMap h = g) :
    (along a f).trans (via a f g h e) = along a g := by
  refine ext e ?_
  simp only [trans,along,via,map_zero,add_zero]

variable [Algebra a.R A] [Algebra.Etale a.R A] [Algebra a.R B] [Algebra.Etale a.R B]

def restrict (a : Point z W) [Algebra a.R A] [Algebra.Etale a.R A]
    [Algebra a.R B] [Algebra.Etale a.R B] (f : A →ₐ[a.R] B) :
    Arrow (a.refine A) (a.refine B) :=
  via a _ _ (Probe.restrict f) (Probe.inc_restrict f)

theorem inc_restrict (f : A →ₐ[a.R] B) :
    (inc a A).trans (restrict a f) = inc a B :=
  along_via _ _ _ _ _

theorem ident_trans (f : Arrow a b) : (ident a).trans f = f := by
  refine ext rfl ?_
  simp only [trans,ident,map_zero,zero_add]

theorem trans_ident (f : Arrow a b) : f.trans (ident b) = f := by
  refine ext rfl ?_
  simp only [trans,ident,Probe.site_ident,res_id,add_zero]

end Arrow

end Twist

end
end ConjectureE.Gabber
