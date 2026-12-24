import ConjectureE.Gabber.TwistFrames

/-! # Root-of-unity transition factors for the twisted line -/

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

namespace Primitive
variable (p : Primitive z W)

theorem difference (s : p.Frame a) (t : p.Frame b) (f : Arrow a b) :
    ∃ u : Sec (μ X n) b.P.test, atTest (Injective.ι _) _ u = res _ f.base.site s.v + f.lift - t.v := by
  apply step_exact
  rw [map_sub,map_add,natural,s.eqn,t.eqn,f.eqn,map_sub,p.atPoint_res]
  abel

def factor (s : p.Frame a) (t : p.Frame b) (f : Arrow a b) : Sec (μ X n) b.P.test :=
  (p.difference s t f).choose

theorem factor_spec (s : p.Frame a) (t : p.Frame b) (f : Arrow a b) :
    atTest (Injective.ι _) _ (p.factor s t f) = res _ f.base.site s.v + f.lift - t.v :=
  (p.difference s t f).choose_spec

theorem factor_id (s : p.Frame a) : p.factor s s (Arrow.ident a) = 0 := by
  apply atTest_injective (Injective.ι _) _
  rw [p.factor_spec,map_zero]
  simp only [Arrow.ident,Probe.site_ident,res_id,add_zero,sub_self]

theorem factor_comp (s : p.Frame a) (t : p.Frame b) (u : p.Frame c)
    (f : Arrow a b) (g : Arrow b c) :
    p.factor s u (f.trans g) = res _ g.base.site (p.factor s t f) + p.factor t u g := by
  apply atTest_injective (Injective.ι _) _
  rw [p.factor_spec,map_add,natural,p.factor_spec,p.factor_spec,map_sub,map_add,res_comp]
  simp only [Arrow.trans,Probe.Map.site_comp]
  abel

theorem factor_adjust (s : p.Frame a) (t : p.Frame b) (f : Arrow a b)
    (u : Sec (μ X n) b.P.test) : p.factor s t (f.adjust u) = p.factor s t f + u := by
  apply atTest_injective (Injective.ι _) _
  rw [map_add,p.factor_spec,p.factor_spec]
  simp only [Arrow.adjust]
  abel

def coeff (s : p.Frame a) (t : p.Frame b) (f : Arrow a b) : b.Rˣ :=
  b.P.scalar (p.factor s t f)

theorem coeff_comp (s : p.Frame a) (t : p.Frame b) (u : p.Frame c)
    (f : Arrow a b) (g : Arrow b c) :
    (p.coeff s u (f.trans g)).val = g.hom (p.coeff s t f).val * (p.coeff t u g).val := by
  rw [coeff,p.factor_comp,Probe.scalar_add,Probe.scalar_res,Units.val_mul]
  rfl

theorem coeff_adjust (s : p.Frame a) (t : p.Frame b) (f : Arrow a b)
    (u : Sec (μ X n) b.P.test) :
    (p.coeff s t (f.adjust u)).val = (p.coeff s t f).val * (b.P.scalar u).val := by
  rw [coeff,p.factor_adjust,Probe.scalar_add,Units.val_mul]
  rfl

end Primitive

end Twist

end
end ConjectureE.Gabber
