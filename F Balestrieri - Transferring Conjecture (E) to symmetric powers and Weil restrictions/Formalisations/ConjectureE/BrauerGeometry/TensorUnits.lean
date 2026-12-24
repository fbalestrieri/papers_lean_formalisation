import ConjectureE.BrauerGeometry.TensorCharts
import ConjectureE.BrauerGeometry.WeightCriterion

/-! # Transition units of the tautological quotient -/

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

open scoped TensorProduct
open Twisted
variable {F H J : Twisted z ⊤ r} {m : ℕ}

open OpenPair
namespace Veronese

variable {E : Twisted z ⊤ 1} {a b : Point z ⊤}

open Param BrauerGeometry.Image AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k]
    {D : Coordinates E} {f : Y ⟶ X}
    {q : Y ⟶ P k D.d} {U V J : Weight.Chart f z}

/-- A nonvanishing quotient coordinate displaying the prescribed
projective point. The base chart carries a full frame. -/
structure Tag (D : Coordinates E) (m : ℕ) (q : Y ⟶ P k D.d) (U : Weight.Chart f z) : Type 1 where
  e : Module.Basis (Fin (m+1)) U.a.R (E.obj U.a)
  l : Module.Basis (Fin 1) U.a.R (D.L.obj U.a)
  full : Full D (l 0)
  v : E.obj U.a →ₛₗ[U.r] U.U.R
  j : Fin (m+1)
  norm : v (e j) = 1
  c : k →+* U.U.R
  shows : Shows c (values D (l 0) v) (U.U.map ≫ q)

namespace Tag
variable (s : Tag D m q U) (t : Tag D m q V) (w : Tag D m q J)

def change (g : Weight.Map U V) : E.obj U.a →ₛₗ[g.base.hom.comp U.r] V.U.R where
  toFun x := g.base.hom (s.v x)
  map_add' x y := by rw [map_add,map_add]
  map_smul' c x := by rw [map_smulₛₗ,smul_eq_mul,map_mul]; rfl

theorem change_values (g : Weight.Map U V) :
    Shows (g.base.hom.comp s.c) (values D (s.l 0) (s.change g)) (V.U.map ≫ q) := by
  have he := s.shows.change g.base.hom
  rw [← Category.assoc,g.base.comm] at he
  have hv : values D (s.l 0) (s.change g) = g.base.hom ∘ values D (s.l 0) s.v := by
    funext i
    simpa only [one_pow,one_mul] using values_change D (s.l 0) s.v (s.change g) g.base.hom
      rfl 1 (fun _ => (one_mul _).symm) i
  rw [hv]
  exact he

theorem unit_exists (hn : 0 < n) (g : Weight.Map U V) :
    ∃ r : V.U.Rˣ, ∀ x, t.v (E.map g.twist x) = r.val * g.base.hom (s.v x) := by
  let v := s.change g
  let w := restrictForm g.twist g.eqn.symm t.v
  obtain ⟨r,hr⟩ := values_along (D := D) g.twist g.eqn.symm s.l t.l
  obtain ⟨a,ha⟩ := t.shows.scale (s.change_values g)
  have he (i) : values D (s.l 0) v i = (a.val * r.val) * values D (s.l 0) w i := by
    rw [show v = s.change g from rfl,ha,hr w t.v (fun _ => rfl),mul_assoc]
  have hv : v (s.e s.j) = 1 := (congrArg g.base.hom s.norm).trans (map_one _)
  exact s.full.recover hn s.e he hv

variable (hn : 0 < n)

def unit (g : Weight.Map U V) : V.U.Rˣ := (s.unit_exists t hn g).choose

theorem unit_spec (g : Weight.Map U V) (x) :
    t.v (E.map g.twist x) = (s.unit t hn g).val * g.base.hom (s.v x) :=
  (s.unit_exists t hn g).choose_spec x

theorem unique (g : Weight.Map U V) (r : V.U.Rˣ)
    (h : ∀ x, t.v (E.map g.twist x) = r.val * g.base.hom (s.v x)) :
    s.unit t hn g = r := by
  apply Units.ext
  have he := (s.unit_spec t hn g (s.e s.j)).symm.trans (h _)
  rwa [s.norm,map_one,mul_one,mul_one] at he

theorem unit_id : s.unit s hn (Weight.Map.ident U) = 1 := by
  apply s.unique
  intro x
  change s.v (E.map (Arrow.ident U.a) x) = 1 * s.v x
  rw [E.id,one_mul]

theorem unit_comp (g : Weight.Map U V) (h : Weight.Map V J) :
    s.unit w hn (g.comp h) =
      Units.map h.base.hom.toMonoidHom (s.unit t hn g) * t.unit w hn h := by
  apply s.unique
  intro x
  change w.v (E.map (g.twist.trans h.twist) x) =
    (h.base.hom (s.unit t hn g).val * (t.unit w hn h).val) * h.base.hom (g.base.hom (s.v x))
  rw [← E.comp,t.unit_spec w hn,s.unit_spec t hn,map_mul]
  ring

theorem unit_adjust (g : Weight.Map U V) (u : Sec (μ X n) V.a.P.test) :
    s.unit t hn (g.adjust u) =
      s.unit t hn g * Units.map V.r.toMonoidHom (V.a.P.scalar u) := by
  apply s.unique
  intro x
  change t.v (E.map (g.twist.adjust u) x) =
    ((s.unit t hn g).val * V.r (V.a.P.scalar u).val) * g.base.hom (s.v x)
  rw [E.weight,pow_one,map_smulₛₗ,smul_eq_mul,s.unit_spec t hn]
  ring

/-- Transition functions on a family of normalized quotient charts. -/
def trivialization (D : Coordinates E) (m : ℕ) (q : Y ⟶ P k D.d)
    (h : ∀ (U : Weight.Chart f z) (x : space U.U.R),
      ∃ (V : Weight.Chart f z) (g : Weight.Map U V) (t : space V.U.R),
        spec g.base.hom t = x ∧ Nonempty (Tag D m q V)) : Weight.Trivialization f z where
  Tag := Tag D m q
  cover := h
  unit s t g := Tag.unit s t hn g
  id s := Tag.unit_id s hn
  comp s t w g h := Tag.unit_comp s t w hn g h
  adjust s t g u := Tag.unit_adjust s t hn g u

end Tag
end Veronese
end Twist
end
end ConjectureE.Gabber
