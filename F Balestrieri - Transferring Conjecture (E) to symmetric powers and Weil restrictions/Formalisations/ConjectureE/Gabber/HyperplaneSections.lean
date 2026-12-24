import ConjectureE.Gabber.TautologicalLine
import ConjectureE.Gabber.PatchesOfCuts

/-! # Evaluation of linear forms on the tautological line -/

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

open scoped TensorProduct
open Twisted
variable {F H J : Twisted z ⊤ r} {m : ℕ}

namespace ProjLine
open ProjectiveSpace AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ} (j : X ⟶ Proj (projGrading k d))

variable [IsClosedImmersion j] (z : Representative X n) (u : projGrading k d 1) {i : Fin (d+1)}

def sectionOf : (line j z).Hom (scalars z ⊤) where
  app a := (form (constants j a.P) u).comp ((equations j z).ι.app a)
  natural f x := form_natural j f.base u x.val

theorem section_coeff (a : Point z ⊤) (h : a.P.Inside (patch j i)) (x : (line j z).obj a) :
    coeff (sectionOf j z u) a x =
      chartEquiv j z a h x * form (constants j a.P) u (frame j h) := by
  have he : coord j z a x = chartEquiv j z a h x • frame j h :=
    funext (eq_frame j z a h x)
  change form (constants j a.P) u (coord j z a x) = _
  rw [he,map_smul,smul_eq_mul]

theorem section_bijective : (sectionOf j z u).BijectiveOn (domain j u) := by
  intro a ha
  apply Hom.bijective_of_local
  intro t
  obtain ⟨i,hi⟩ := cover j (a.P.map t)
  refine ⟨patch j i ⊓ domain j u,⟨hi,ha t⟩,?_⟩
  intro b hb
  have g : b.P.Inside (patch j i) := fun s => (hb s).1
  have hu := (frame_domain j g u).mp fun s => (hb s).2
  let e := (chartEquiv j z b g).trans (LinearEquiv.smulOfUnit (M := b.R) hu.unit)
  have he : (coeff (sectionOf j z u) b : (line j z).obj b → b.R) = e := by
    funext x
    rw [section_coeff j z u b g,mul_comm]
    rfl
  change Function.Bijective (coeff (sectionOf j z u) b)
  rw [he]
  exact e.bijective

def scale : Scale z (domain j u) :=
  ⟨line j z,line_bundle j z,sectionOf j z u,section_bijective j z u⟩

theorem cuts : (scale j z u).Cuts := by
  intro a x hx t
  obtain ⟨i,hi⟩ := cover j (a.P.map t)
  let D := pull j i
  have ht : t ∈ Set.range (spec (D.inc a.P).hom) := by rw [D.range_eq]; exact hi
  obtain ⟨s,rfl⟩ := ht
  have hu : IsUnit ((D.into a).hom (coeff (sectionOf j z u) a x)) := hx.map _
  rw [coeff_nat,section_coeff j z u _ (D.inside a.P)] at hu
  have hd := (frame_domain j (D.inside a.P) u).mpr (isUnit_of_mul_isUnit_right hu)
  rw [← Scheme.Hom.comp_apply,(D.inc a.P).comm]
  exact hd s

end ProjLine

end Twist

end
end ConjectureE.Gabber
