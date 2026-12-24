import ConjectureE.Gabber.ExtensionMap
import ConjectureE.Gabber.ChangeOfProbes
import ConjectureE.Gabber.FiniteFreeBundle

/-! # The induced map of twisted affine test categories -/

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

open OpenPair
namespace Principal
variable {z : Representative (space R) n} {W : (space R).Opens}

variable {k : Type} [Field k] [Infinite k] (p : space R ⟶ space k) [LocallyOfFiniteType p]

open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {a b c : Point z W}

local instance coordAlgebra (a : Point z W) : Algebra R a.R := (coord a).toAlgebra

theorem coord_etale (a : Point z W) : Algebra.Etale R a.R := by
  apply RingHom.etale_algebraMap.mp
  apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom (coord a))).mp
  change Etale (spec (coord a))
  rw [spec_coord]
  infer_instance

def coordMap (f : Arrow a b) : a.R →ₐ[R] b.R :=
  { f.hom with commutes' := fun t => DFunLike.congr_fun (coord_nat f) t }

variable (B) [Algebra R B]

def extension (a : Point z W) : Change (spec (algebraMap R B)) a.P where
  target := {
    R := a.R ⊗[R] B
    map := spec (algebraMap B (a.R ⊗[R] B))
    et := by
      haveI := coord_etale a
      haveI := Extension.etale (R := R) (A := a.R) B
      exact etale_spec B (a.R ⊗[R] B) }
  hom := algebraMap a.R (a.R ⊗[R] B)
  square := by
    change spec (algebraMap a.R (a.R ⊗[R] B)) ≫ a.P.map =
      spec (algebraMap B (a.R ⊗[R] B)) ≫ spec (algebraMap R B)
    rw [← spec_coord,spec_comp,spec_comp]
    exact congrArg spec ((IsScalarTower.algebraMap_eq R a.R (a.R ⊗[R] B)).symm.trans
      (IsScalarTower.algebraMap_eq R B (a.R ⊗[R] B)))

abbrev extended (a : Point z W) := Change.pt a (extension B a)

def extensionMap (f : Arrow a b) : (extension B a).target.Map (extension B b).target where
  hom := (Extension.induced B (coordMap f)).toRingHom
  comm := by
    change spec (Extension.induced B (coordMap f)).toRingHom ≫
      spec (algebraMap B (a.R ⊗[R] B)) = spec (algebraMap B (b.R ⊗[R] B))
    rw [spec_comp,Extension.induced_right]

def extendArrow (f : Arrow a b) : Arrow (extended B a) (extended B b) :=
  Change.arrow (extension B a) (extension B b) f (extensionMap B f)
    (Extension.induced_left B (coordMap f))

theorem extend_id (a : Point z W) :
    extendArrow B (Arrow.ident a) = Arrow.ident (extended B a) := by
  refine Arrow.ext (Probe.Map.ext (Extension.induced_id (R := R) (A := a.R) B)) ?_
  exact map_zero ((extension B a).chain n).zero

theorem extend_comp (f : Arrow a b) (g : Arrow b c) :
    (extendArrow B f).trans (extendArrow B g) = extendArrow B (f.trans g) := by
  apply Change.arrow_trans
  exact Probe.Map.ext (Extension.induced_comp B (coordMap f) (coordMap g)).symm

end Principal

end Twist

end
end ConjectureE.Gabber
