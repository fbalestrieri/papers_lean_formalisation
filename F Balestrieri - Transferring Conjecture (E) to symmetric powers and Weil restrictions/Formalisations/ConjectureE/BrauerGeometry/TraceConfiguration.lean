import ConjectureE.BrauerGeometry.TraceObstruction
import ConjectureE.SymmetricModels.Ordered
import ConjectureE.SymmetricModels.TwoActions

/-! # The ordered configuration is a torsor tested by two-step arcs -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open Equiv
namespace Configuration
variable {V : Scheme.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : X ⟶ space k} {s : V ⟶ space k} (D : Symmetric.Ordered p s ι)

def site : V.Etale := MorphismProperty.Over.mk ⊤ D.q D.etale

def arrow : site D ⟶ Brauer.topTest V :=
  MorphismProperty.Over.homMk D.q (Category.comp_id _)

variable [IsReduced D.U] [IsSeparated s]

def turn (g : Perm ι) : site D ⟶ site D :=
  MorphismProperty.Over.homMk (D.action g) (D.action_q g)

theorem torsor : Torsor (arrow D) (turn D) := by
  refine ⟨D.surjective,?_,?_,?_,?_,?_⟩
  · apply MorphismProperty.Over.Hom.ext
    exact D.action_one
  · intro g h
    apply MorphismProperty.Over.Hom.ext
    exact D.action_mul g h
  · intro g
    apply MorphismProperty.Over.Hom.ext
    exact D.action_q g
  · intro W hw a g h e
    let x := W.left.fromSpecResidueField hw.some
    have hh : a.left ≫ D.action g = a.left ≫ D.action h :=
      congrArg (fun f : W ⟶ site D => f.left) e
    exact D.free (x := x ≫ a.left) (by rw [Category.assoc,Category.assoc,hh])
  intro W a b e w
  let x := W.left.fromSpecResidueField w
  have hh : a.left ≫ D.q = b.left ≫ D.q :=
    congrArg (fun f : W ⟶ Brauer.topTest V => f.left) e
  obtain ⟨g,hg⟩ := D.transitive (x ≫ a.left) (x ≫ b.left)
    (by rw [Category.assoc,Category.assoc,hh])
  rw [Category.assoc] at hg
  let t := IsLocalRing.closedPoint (W.left.residueField w)
  obtain ⟨R,j,_,ha,u,hu⟩ := Gabber.Twist.Weight.Refine.equalize D.q
    (a.left ≫ D.action g) b.left (by rw [Category.assoc,D.action_q,hh]) x hg t
  let T : V.Etale := MorphismProperty.Over.mk ⊤ (j ≫ W.hom) (inferInstance : Etale _)
  let i : T ⟶ W := MorphismProperty.Over.homMk j rfl
  refine ⟨T,i,u,hu.trans (Scheme.fromSpecResidueField_apply _ _),g,?_⟩
  apply MorphismProperty.Over.Hom.ext
  exact ha

variable [CharZero k] [Smooth p] [GeometricallyIntegral p] [AlgebraicGeometry.IsIntegral X]
  [Nontrivial X]

theorem tests {i j : ι} (hij : i ≠ j) : Tests (turn D) (D.q ≫ s) i j := by
  intro β hβ
  obtain ⟨A,a,ha,e,hδ,hγ⟩ := Symmetric.Arcs.two_actions p i j hij β hβ
  let t := spec (algebraMap k A.outer.E)
  let v := D.lift t a e ha
  have step (g : Perm ι) (σ : A.outer.E ≃ₐ[k] A.outer.E)
      (h : ∀ l, spec σ.toAlgHom.toRingHom ≫ a l = a (g l)) :
      v ≫ D.action g = spec σ.toAlgHom.toRingHom ≫ v := by
    have e' (l : ι) : (v ≫ D.action g) ≫ D.j ≫ D.π l =
        (spec σ.toAlgHom.toRingHom ≫ v) ≫ D.j ≫ D.π l := by
      rw [Category.assoc,D.action_eval,D.lift_eval,Category.assoc,D.lift_eval,h]
    apply D.ext _ e'
    simpa only [Category.assoc,D.product.over] using congrArg (· ≫ p) (e' i)
  exact ⟨A,v,D.lift_over t a e ha,step _ _ hδ,step _ _ hγ⟩

end Configuration

end
end ConjectureE.BrauerGeometry.Trace
