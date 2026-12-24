import ConjectureE.Gabber.TwistedCandidates
import ConjectureE.Gabber.SemilocalBasis

/-! # Changing the probe of an ordinary module -/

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

namespace Twisted
variable {F H J : Twisted z W r} {m : ℕ}

open scoped TensorProduct
namespace Ordinary
variable {P Q : Probe X}

theorem finite (E : F.Ordinary P) (h : P.Inside W) (hf : F.Coherent) :
    Module.Finite P.R E.obj := by
  obtain ⟨S,_,_,_,_,⟨s⟩⟩ := Mark.cover z P
  haveI := hf (s.pt h)
  exact (E.cart (s.pt h) s.inc).finite
    ((RingHom.faithfullyFlat_algebraMap_iff (R := P.R) (S := S)).mpr inferInstance)

variable (E : F.Ordinary P) (u : P.Map Q) (i : V ≤ W)

theorem change :
    ∃ D : (F.restrict i).Ordinary Q, ∃ f : E.obj → D.obj, Cartesian u.hom f := by
  letI := u.hom.toAlgebra
  let A := Q.R ⊗[P.R] E.obj
  let f : E.obj → A := fun x => (1 : Q.R) ⊗ₜ[P.R] x
  have hf : Cartesian u.hom f := Cartesian.tensor P.R Q.R _
  have ext (a : Point z V) (g : Q.Map a.P) :
      ∃ v : A → F.obj (a.grow i), Cartesian g.hom v ∧
        ∀ x, v (f x) = E.inc (a.grow i) (u.thenMap g) x :=
    Selected.factor (k := g.hom) rfl hf (E.cart (a.grow i) (u.thenMap g))
  choose v hv he using ext
  refine ⟨⟨mods Q.R A,v,hv,?_⟩,f,hf⟩
  intro a b g j x
  refine congrFun (hf.determine ((F.cart (j.grow i)).lin.comp (hv a g).lin)
    (hv b (g.thenMap j.base)).lin ?_) x
  intro t
  simp only [Function.comp_apply,he,E.natural]
  rfl

end Ordinary

end Twisted

end Twist

end
end ConjectureE.Gabber
