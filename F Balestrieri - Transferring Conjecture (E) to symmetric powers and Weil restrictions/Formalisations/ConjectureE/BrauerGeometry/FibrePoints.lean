import ConjectureE.BrauerGeometry.WeightCharts

/-! # Tagged points above a field and their changes of scalars -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight.Fibre
open SheafLift SheafLift.RootTrace Infinitesimal ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 840000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n m : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {F L K M : Type} [Field F] [Field L] [Field K] [Field M]
    [Algebra F L] [Algebra F K] [Algebra F M]
    {y : space F ⟶ X} {z : Representative X n} {A : Trivialization y z}

/-- A tagged chart with a lift of the given field-valued base point. -/
structure Point (A : Trivialization y z) (L : Type) [Field L] [Algebra F L] where
  C : Chart y z
  tag : A.Tag C
  r : C.U.R →+* L
  hr : spec r ≫ C.U.map = toBase F L

/-- Arrows point towards finer étale charts. -/
structure Arrow (P Q : Point A L) where
  g : Weight.Map P.C Q.C
  eqn : Q.r.comp g.base.hom = P.r

namespace Arrow
variable {P Q T : Point A L}

def ident (P : Point A L) : Arrow P P :=
  ⟨Weight.Map.ident P.C,rfl⟩

def comp (f : Arrow P Q) (g : Arrow Q T) : Arrow P T :=
  ⟨f.g.comp g.g,by
    change T.r.comp (g.g.base.hom.comp f.g.base.hom) = P.r
    rw [← RingHom.comp_assoc,g.eqn,f.eqn]⟩

def adjust (f : Arrow P Q) (u : Sec (μ X n) Q.C.a.P.test) : Arrow P Q :=
  ⟨f.g.adjust u,f.eqn⟩

@[ext] theorem ext {f g : Arrow P Q} (h : f.g = g.g) : f = g := by
  cases f
  cases g
  simp only [mk.injEq]
  exact h

end Arrow

namespace Point

variable (P : Point A L)

def extend (i : L →ₐ[F] K) : Point A K :=
  ⟨P.C,P.tag,i.toRingHom.comp P.r,by
    rw [← spec_comp,Category.assoc,P.hr]
    change spec i.toRingHom ≫ spec (algebraMap F L) = spec (algebraMap F K)
    rw [spec_comp]
    exact congrArg spec (RingHom.ext fun x => i.commutes x)⟩

abbrev conjugate (σ : Gal(L/F)) : Point A L := P.extend σ.toAlgHom

/-- The composite map from the twisted probe ring to the point's field. -/
def scalar : P.C.a.R →+* L := P.r.comp P.C.r

theorem scalar_over : spec P.scalar ≫ P.C.a.P.map = toBase F L ≫ y := by
  rw [scalar,← spec_comp,Category.assoc,P.C.comm,← Category.assoc,P.hr]

theorem scalar_along {a : Twist.Point z ⊤} (f : Twist.Arrow a P.C.a) :
    spec (P.scalar.comp f.hom) ≫ a.P.map = toBase F L ≫ y := by
  rw [← spec_comp,Category.assoc,f.base.comm,P.scalar_over]

end Point

namespace Arrow
variable {P Q : Point A L} (f : Arrow P Q)

def extend (i : L →ₐ[F] K) : Arrow (P.extend i) (Q.extend i) :=
  ⟨f.g,by
    change (i.toRingHom.comp Q.r).comp f.g.base.hom = i.toRingHom.comp P.r
    rw [RingHom.comp_assoc,f.eqn]⟩

theorem scalar_comp : Q.scalar.comp f.g.twist.hom = P.scalar := by
  rw [Point.scalar,Point.scalar,RingHom.comp_assoc,← f.g.eqn,← RingHom.comp_assoc,f.eqn]

end Arrow

end
end ConjectureE.Gabber.Twist.Weight.Fibre
