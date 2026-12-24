import ConjectureE.Gabber.LocalPresentations

/-! # Extending a twisted module from a collection of local choices -/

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

variable {D : Tags z W}

namespace LocalData
variable (F : LocalData D r)

variable {F}

theorem valAt_adjust (E : F.Model a) (f : Arrow a b) (s : D.Tag b)
    (u : Sec (μ X n) b.P.test) (x : E.obj) :
    valAt E (f.adjust u) s x = (b.P.scalar u).val ^ r • valAt E f s x := by
  have he := valAt_nat E f ((Arrow.ident b).adjust u) s s x
  rw [Arrow.trans_adjust,Arrow.trans_ident,F.weight,F.id] at he
  exact he.symm

theorem extend_map (E : F.Model a) (H : F.Model b) (f : Arrow a b) :
    ∃ k : E.obj → H.obj, Cartesian f.hom k ∧
      ∀ {c : Point z W} (g : Arrow b c) (t : D.Tag c) (x : E.obj),
        valAt H g t (k x) = valAt E (f.trans g) t x := by
  obtain ⟨S,_,_,_,_,⟨s⟩⟩ := Tagged.cover D b
  let v : ∀ {A : Type} [CommRing A] [Algebra b.R A] (p : Tagged D b A), E.obj → F.obj p.tag :=
    fun p => valAt E (f.trans p.i) p.tag
  have hc : Cartesian ((algebraMap b.R S).comp f.hom) (v s) := by
    have e : (f.trans s.i).hom = (algebraMap b.R S).comp f.hom :=
      congrArg (fun u => RingHom.comp u f.hom) s.hom
    rw [← e]
    exact valAt_cart E (f.trans s.i) s.tag
  have hn {A B : Type} [CommRing A] [CommRing B] [Algebra b.R A] [Algebra b.R B]
      (p : Tagged D b A) (q : Tagged D b B) (u : A →ₐ[b.R] B) (x : E.obj) :
      F.map p.tag q.tag (p.change q u) (v p x) = v q x := by
    dsimp only [v]
    rw [valAt_nat,Arrow.assoc,Tagged.triangle]
  obtain ⟨k,hk,hk'⟩ := H.compare (S := S) s v hc hn
  refine ⟨k,hk,?_⟩
  intro c g t x
  letI := g.hom.toAlgebra
  exact hk' (A := c.R) (Tagged.mkArrow g t) x

variable (E : ∀ a, F.Model a)

def mapTo (f : Arrow a b) : (E a).obj → (E b).obj :=
  (extend_map (E a) (E b) f).choose

theorem mapTo_val (f : Arrow a b) (g : Arrow b c) (t : D.Tag c) (x : (E a).obj) :
    valAt (E b) g t (mapTo E f x) = valAt (E a) (f.trans g) t x :=
  (extend_map (E a) (E b) f).choose_spec.2 g t x

def extend : Twisted z W r where
  obj a := (E a).obj
  map f := mapTo E f
  cart f := (extend_map (E _) (E _) f).choose_spec.1
  id a x := by
    apply valAt_ext (E a)
    intro b g t
    rw [mapTo_val,Arrow.ident_trans]
  comp {a b c} f g x := by
    apply valAt_ext (E c)
    intro d i t
    rw [mapTo_val,mapTo_val,mapTo_val,Arrow.assoc]
  weight {a b} f u x := by
    apply valAt_ext (E b)
    intro c i t
    rw [mapTo_val,Arrow.adjust_trans,valAt_adjust,Probe.scalar_res,
      (valAt_cart (E b) i t).lin.smul,map_pow,mapTo_val]
    rfl

end LocalData

end Twist

end
end ConjectureE.Gabber
