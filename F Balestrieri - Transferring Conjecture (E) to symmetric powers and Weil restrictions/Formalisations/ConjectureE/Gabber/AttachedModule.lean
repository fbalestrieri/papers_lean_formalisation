import ConjectureE.Gabber.AffineWindow

/-! # Extending an ordinary module to the affine étale site -/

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
namespace Window
variable (U : Window W) (M : Type) [AddCommGroup M] [Module U.R M]

def fibre (a : Point z W) : ModObj a.R :=
  letI := (U.toPoint a).hom.toAlgebra
  mods a.R (a.R ⊗[U.R] M)

def inc (a : Point z W) (x : M) : U.fibre M a :=
  letI := (U.toPoint a).hom.toAlgebra
  (1 : a.R) ⊗ₜ[U.R] x

theorem inc_cart (a : Point z W) : Cartesian (U.toPoint a).hom (U.inc M a) := by
  letI := (U.toPoint a).hom.toAlgebra
  exact Cartesian.tensor U.R a.R M

theorem transfer (f : Arrow a b) :
    ∃ k : U.fibre M a → U.fibre M b, Cartesian f.hom k ∧
      ∀ x, k (U.inc M a x) = U.inc M b x := by
  have he : f.hom.comp (U.toPoint a).hom = (U.toPoint b).hom :=
    congrArg Probe.Map.hom (U.point_comp f)
  have hc : Cartesian (f.hom.comp (U.toPoint a).hom) (U.inc M b) :=
    he.symm ▸ U.inc_cart M b
  obtain ⟨k,⟨hk,e⟩,_⟩ := (U.inc_cart M a).extend hc.lin
  exact ⟨k,(U.inc_cart M a).of_comp hk (by rw [show k ∘ U.inc M a = U.inc M b from funext e]; exact hc),e⟩

def resMap (f : Arrow a b) := (U.transfer M f).choose

theorem res_cart (f : Arrow a b) : Cartesian f.hom (U.resMap M f) :=
  (U.transfer M f).choose_spec.1

theorem res_inc (f : Arrow a b) (x : M) : U.resMap M f (U.inc M a x) = U.inc M b x :=
  (U.transfer M f).choose_spec.2 x

def attached (z : Representative X n) : Twisted z W 0 where
  obj := U.fibre M
  map := U.resMap M
  cart := U.res_cart M
  id a x := by
    have hl : LinearOver (RingHom.id a.R) (id : U.fibre M a → U.fibre M a) :=
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    exact congrFun ((U.inc_cart M a).determine (U.res_cart M (Arrow.ident a)).lin hl
      (U.res_inc M (Arrow.ident a))) x
  comp {a b c} f g x := by
    exact congrFun ((U.inc_cart M a).determine
      ((U.res_cart M g).lin.comp (U.res_cart M f).lin) (U.res_cart M (f.trans g)).lin
      (fun m => by simp only [Function.comp_apply,res_inc])) x
  weight {a b} f u x := by
    rw [pow_zero,one_smul]
    exact congrFun ((U.inc_cart M a).determine (U.res_cart M (f.adjust u)).lin
      (U.res_cart M f).lin (fun m => by rw [res_inc,res_inc])) x

def model (z : Representative X n) : (U.attached M z).Ordinary U.P where
  obj := mods U.R M
  inc a _ := U.inc M a
  cart a f := by rw [U.unique f (U.toPoint a)]; exact U.inc_cart M a
  natural _ i := U.res_inc M i

theorem attached_bundle (z : Representative X n) [Module.Finite U.R M]
    [Module.Projective U.R M] {m : ℕ} (h : ∀ p : PrimeSpectrum U.R, Module.rankAtStalk M p = m) :
    (U.attached M z).Bundle m where
  finite a := by
    letI := (U.toPoint a).hom.toAlgebra
    exact inferInstanceAs (Module.Finite a.R (a.R ⊗[U.R] M))
  proj a := by
    letI := (U.toPoint a).hom.toAlgebra
    exact inferInstanceAs (Module.Projective a.R (a.R ⊗[U.R] M))
  rank a p := ((U.inc_cart M a).rank p).trans (h _)

end Window

end Twist

end
end ConjectureE.Gabber
