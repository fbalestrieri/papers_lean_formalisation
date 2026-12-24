import ConjectureE.Gabber.LocalTwistedData

/-! # The atlas of all arrows from one primitive to marked primitives -/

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
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

variable {D : Tags z W}

structure Tagged (D : Tags z W) (a : Point z W) (A : Type) [CommRing A] [Algebra a.R A] where
  m : Mark z a.P A
  i : Arrow a (m.pt a.inside)
  eqn : i.base = m.inc
  tag : D.Tag (m.pt a.inside)

namespace Tagged

variable [Algebra a.R A] [Algebra a.R B] [Algebra a.R T]

abbrev target (s : Tagged D a A) := s.m.pt a.inside

theorem hom (s : Tagged D a A) : s.i.hom = algebraMap a.R A :=
  congrArg Probe.Map.hom s.eqn

def change (s : Tagged D a A) (t : Tagged D a B) (f : A →ₐ[a.R] B) :
    Arrow s.target t.target :=
  s.i.between t.i (s.m.change t.m f) (by rw [s.eqn,t.eqn,Mark.inc_change])

theorem triangle (s : Tagged D a A) (t : Tagged D a B) (f : A →ₐ[a.R] B) :
    s.i.trans (s.change t f) = t.i := Arrow.trans_between _ _ _ _

theorem change_id (s : Tagged D a A) : s.change s (AlgHom.id a.R A) = Arrow.ident s.target := by
  refine Arrow.cancel s.i rfl ?_
  rw [triangle,Arrow.trans_ident]

theorem change_comp (s : Tagged D a A) (t : Tagged D a B) (u : Tagged D a T)
    (f : A →ₐ[a.R] B) (g : B →ₐ[a.R] T) :
    (s.change t f).trans (t.change u g) = s.change u (g.comp f) := by
  refine Arrow.cancel s.i rfl ?_
  rw [← Arrow.assoc,triangle,triangle,triangle]

theorem next (s : Tagged D a A) (B : Type) [CommRing B]
    [Algebra a.R B] [Algebra A B] [IsScalarTower a.R A B] [Algebra.Etale A B] :
    Nonempty (Tagged D a B) := by
  letI : Algebra s.target.R B := ‹Algebra A B›
  haveI : Algebra.Etale s.target.R B := ‹Algebra.Etale A B›
  obtain ⟨t⟩ := D.refine s.target B s.tag
  refine ⟨s.m.next B,s.i.trans (Arrow.inc s.target B),?_,t⟩
  apply Probe.Map.ext
  change (algebraMap A B).comp s.i.hom = algebraMap a.R B
  rw [s.hom,← IsScalarTower.algebraMap_eq]

def atlas (D : Tags z W) (a : Point z W) : Cech.Atlas a.R where
  Mark A := Tagged D a A
  refine := fun {_ B} _ _ _ _ _ _ _ s => s.next B

def mkArrow (f : Arrow a b) (t : D.Tag b) :
    letI := f.hom.toAlgebra
    Tagged D a b.R := by
  letI := f.hom.toAlgebra
  exact ⟨Twisted.marking b f.base,f,rfl,t⟩

theorem cover (D : Tags z W) (a : Point z W) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra a.R S) (_ : Algebra.Etale a.R S)
      (_ : Module.FaithfullyFlat a.R S), Nonempty (Tagged D a S) := by
  obtain ⟨S,_,_,_,_,⟨t⟩⟩ := D.cover a
  exact ⟨S,_,_,inferInstance,inferInstance,⟨⟨(a.refine S).P.map,rfl,(a.refine S).prim,
    (a.refine S).eqn⟩,Arrow.inc a S,rfl,t⟩⟩

end Tagged

end Twist

end
end ConjectureE.Gabber
