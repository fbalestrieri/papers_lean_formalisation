import ConjectureE.Gabber.OrdinaryTwists

/-! # Factorisation of arrows after fixing the map on affine probes -/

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

namespace Arrow

theorem cancel (f : Arrow a b) {g i : Arrow b c}
    (h : g.base = i.base) (e : f.trans g = f.trans i) : g = i := by
  apply ext h
  have he : res _ g.base.site f.lift + g.lift = res _ i.base.site f.lift + i.lift :=
    congrArg Arrow.lift e
  rw [h] at he
  exact add_left_cancel he

/-- Two lifts with common source determine the lift of any triangle
between the underlying affine tests. -/
def between (f : Arrow a b) (g : Arrow a c) (u : b.P.Map c.P)
    (e : f.base.thenMap u = g.base) : Arrow b c where
  base := u
  lift := g.lift - res _ u.site f.lift
  eqn := by
    rw [map_sub,natural,g.eqn,f.eqn,map_sub,res_comp,← Probe.Map.site_comp,e]
    abel

theorem trans_between (f : Arrow a b) (g : Arrow a c) (u : b.P.Map c.P)
    (e : f.base.thenMap u = g.base) : f.trans (f.between g u e) = g := by
  refine ext e ?_
  simp only [trans,between,add_sub_cancel]

theorem between_unique (f : Arrow a b) (i : Arrow b c) :
    f.between (f.trans i) i.base rfl = i :=
  cancel f rfl (trans_between _ _ _ _)

end Arrow

/-- Extra choices on affine étale tests. -/
structure Tags (z : Representative X n) (W : X.Opens) where
  Tag : Point z W → Type 1
  refine : ∀ (a : Point z W) (S : Type) [CommRing S] [Algebra a.R S] [Algebra.Etale a.R S],
    Tag a → Nonempty (Tag (a.refine S))
  cover : ∀ a : Point z W, ∃ (S : Type) (_ : CommRing S) (_ : Algebra a.R S)
    (_ : Algebra.Etale a.R S) (_ : Module.FaithfullyFlat a.R S), Nonempty (Tag (a.refine S))

/-- The transition maps are required for all arrows, even those which
do not preserve the extra choices. -/
structure LocalData (D : Tags z W) (r : ℕ) where
  obj : ∀ {a : Point z W}, D.Tag a → ModObj a.R
  map : ∀ {a b : Point z W} (s : D.Tag a) (t : D.Tag b), Arrow a b → obj s → obj t
  cart : ∀ {a b : Point z W} (s : D.Tag a) (t : D.Tag b) (f : Arrow a b),
    Cartesian f.hom (map s t f)
  id : ∀ {a : Point z W} (s : D.Tag a) (x : obj s), map s s (Arrow.ident a) x = x
  comp : ∀ {a b c : Point z W} (s : D.Tag a) (t : D.Tag b) (u : D.Tag c)
    (f : Arrow a b) (g : Arrow b c) (x : obj s),
    map t u g (map s t f x) = map s u (f.trans g) x
  weight : ∀ {a b : Point z W} (s : D.Tag a) (t : D.Tag b) (f : Arrow a b)
    (u : Sec (μ X n) b.P.test) (x : obj s),
    map s t (f.adjust u) x = (b.P.scalar u).val ^ r • map s t f x

end Twist

end
end ConjectureE.Gabber
