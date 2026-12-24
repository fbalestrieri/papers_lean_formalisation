import ConjectureE.Gabber.TwistArrows
import ConjectureE.Gabber.ProbeScalars

/-! # Weight-one units on affine charts over twisted probes -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight
open SheafLift SheafLift.RootTrace Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

/-- An affine étale chart of the source of a morphism over a twisted
probe of the target. The map between their rings need not be étale. -/
structure Chart (f : Y ⟶ X) (z : Representative X n) where
  U : Probe Y
  a : Point z ⊤
  r : a.R →+* U.R
  comm : spec r ≫ a.P.map = U.map ≫ f

variable {C D E F : Chart f z}

def Chart.restrict (C : Chart f z) {V : Probe Y} (g : C.U.Map V) : Chart f z :=
  ⟨V,C.a,g.hom.comp C.r,by
    rw [← spec_comp,Category.assoc,C.comm,← Category.assoc,g.comm]⟩

/-- Both probes vary in a chart map. The arrow includes the choice
of a primitive for the difference between the two local objects. -/
structure Map (C D : Chart f z) where
  base : C.U.Map D.U
  twist : Arrow C.a D.a
  eqn : base.hom.comp C.r = D.r.comp twist.hom

namespace Map

def ident (C : Chart f z) : Map C C :=
  ⟨C.U.ident,Arrow.ident C.a,rfl⟩

def restrict (C : Chart f z) {V : Probe Y} (g : C.U.Map V) : Map C (C.restrict g) :=
  ⟨g,Arrow.ident C.a,rfl⟩

def comp (g : Map C D) (h : Map D E) : Map C E :=
  ⟨g.base.thenMap h.base,g.twist.trans h.twist,by
    change (h.base.hom.comp g.base.hom).comp C.r =
      E.r.comp (h.twist.hom.comp g.twist.hom)
    rw [RingHom.comp_assoc,g.eqn,← RingHom.comp_assoc,h.eqn,RingHom.comp_assoc]⟩

def adjust (g : Map C D) (u : Sec (μ X n) D.a.P.test) : Map C D :=
  ⟨g.base,g.twist.adjust u,g.eqn⟩

end Map

/-- Local choices of frames and transition units of weight one. Frames
are only required on jointly surjective étale refinements. -/
structure Trivialization (f : Y ⟶ X) (z : Representative X n) where
  Tag : Chart f z → Type 1
  cover : ∀ (C : Chart f z) (x : space C.U.R),
    ∃ (D : Chart f z) (g : Map C D) (t : space D.U.R),
      spec g.base.hom t = x ∧ Nonempty (Tag D)
  unit : ∀ {C D : Chart f z}, Tag C → Tag D → Map C D → D.U.Rˣ
  id : ∀ {C : Chart f z} (s : Tag C), unit s s (Map.ident C) = 1
  comp : ∀ {C D E : Chart f z} (s : Tag C) (t : Tag D) (v : Tag E) (g : Map C D) (h : Map D E),
    unit s v (g.comp h) = Units.map h.base.hom.toMonoidHom (unit s t g) * unit t v h
  adjust : ∀ {C D : Chart f z} (s : Tag C) (t : Tag D) (g : Map C D) (u : Sec (μ X n) D.a.P.test),
    unit s t (g.adjust u) = unit s t g * Units.map D.r.toMonoidHom (D.a.P.scalar u)

end
end ConjectureE.Gabber.Twist.Weight
