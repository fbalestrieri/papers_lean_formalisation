import ConjectureE.Gabber.LocalTwistedLines

/-! # Transport of local primitives to a change of base -/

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

/-- A commuting square of affine étale probes for a fixed base change. -/
structure Change (q : Y ⟶ X) (U : Probe X) where
  target : Probe Y
  hom : U.R →+* target.R
  square : spec hom ≫ U.map = target.map ≫ q

namespace Change
variable {q : Y ⟶ X} {U : Probe X} (L : Change q U)

abbrev chain (n : ℕ) := rootsMap n q (V := L.target.test) (T := U.test) (spec L.hom) L.square

theorem scalar (u : Sec (μ X n) U.test) :
    L.target.scalar ((L.chain n).coeff u) = Units.map L.hom.toMonoidHom (U.scalar u) := by
  apply (Units.mapEquiv
    (Scheme.ΓSpecIso (.of L.target.R)).symm.commRingCatIsoToRingEquiv.toMulEquiv).injective
  change Units.map (Scheme.ΓSpecIso (.of L.target.R)).inv.hom.toMonoidHom _ =
    Units.map (Scheme.ΓSpecIso (.of L.target.R)).inv.hom.toMonoidHom _
  rw [Probe.scalar_inv,← gamma_unit,Probe.scalar_inv,rootUnit_pull]
  rfl

def pt (a : Point z W) (L : Change q a.P) : Point (pullRep q z) ⊤ where
  P := L.target
  inside _ := trivial
  prim := (L.chain n).first a.prim
  eqn := by
    rw [← ChainMap.last_comm,a.eqn]
    exact pull_value q (rootsSecond n q) z (V := L.target.test) (U := a.P.test)
      (spec L.hom) L.square

variable (D : Change q a.P) (E : Change q b.P) (F : Change q c.P)

theorem compatible (f : a.P.Map b.P) (g : D.target.Map E.target)
    (e : g.hom.comp D.hom = E.hom.comp f.hom) :
    (E.chain n).Square (D.chain n) f.site g.site := by
  apply rootsSquare
  exact (spec_comp f.hom E.hom).trans
    ((congrArg spec e.symm).trans (spec_comp D.hom g.hom).symm)

def arrow (f : Arrow a b) (g : D.target.Map E.target)
    (e : g.hom.comp D.hom = E.hom.comp f.hom) : Arrow (pt a D) (pt b E) where
  base := g
  lift := (E.chain n).zero f.lift
  eqn := by
    change atTest (step _) E.target.test ((E.chain n).zero f.lift) = _
    rw [← ChainMap.step_comm,f.eqn,map_sub,(D.compatible E f.base g e).first]
    rfl

theorem arrow_trans (f : Arrow a b) (i : Arrow b c)
    (g : D.target.Map E.target) (j : E.target.Map F.target)
    (e : g.hom.comp D.hom = E.hom.comp f.hom) (h : j.hom.comp E.hom = F.hom.comp i.hom)
    (l : D.target.Map F.target) (hl : g.thenMap j = l)
    (u : l.hom.comp D.hom = F.hom.comp (f.trans i).hom) :
    (D.arrow E f g e).trans (E.arrow F i j h) = D.arrow F (f.trans i) l u := by
  refine Arrow.ext hl ?_
  change res _ j.site ((E.chain n).zero f.lift) + (F.chain n).zero i.lift =
    (F.chain n).zero (res _ i.base.site f.lift + i.lift)
  rw [map_add,(E.compatible F i.base j h).zero]

theorem arrow_adjust (f : Arrow a b) (g : D.target.Map E.target)
    (e : g.hom.comp D.hom = E.hom.comp f.hom) (u : Sec (μ X n) b.P.test) :
    D.arrow E (f.adjust u) g e = (D.arrow E f g e).adjust ((E.chain n).coeff u) := by
  refine Arrow.ext rfl ?_
  simp only [arrow,Arrow.adjust,map_add,ChainMap.inc]
  rfl

end Change

end Twist

end
end ConjectureE.Gabber
