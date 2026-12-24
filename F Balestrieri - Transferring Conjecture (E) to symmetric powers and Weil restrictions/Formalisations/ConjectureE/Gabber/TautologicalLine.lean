import ConjectureE.Gabber.TautologicalEquations

/-! # Trivializations of the tautological line -/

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
local notation "Idx" => Fin (d+1)

variable [IsClosedImmersion j] (z : Representative X n) {i : Fin (d+1)}

def coord (a : Point z ⊤) (x : (line j z).obj a) : Idx → a.R := x.val

theorem eq_frame (a : Point z ⊤) (h : a.P.Inside (patch j i)) (x : (line j z).obj a)
    (l : Idx) : coord j z a x l = coord j z a x i * frame j h l := by
  have he : Function.Injective ((pull j i).inc a.P).hom :=
    ((pull j i).unit_bijective (scalars z ⊤) le_top a h).1
  apply he
  rw [map_mul,frame_nat]
  have hx := congrFun (congrFun (LinearMap.mem_ker.mp x.property) i) l
  exact sub_eq_zero.mp hx

theorem frame_ker (a : Point z ⊤) (h : a.P.Inside (patch j i)) :
    frame j h ∈ LinearMap.ker ((equations j z).app a) := by
  rw [LinearMap.mem_ker]
  funext t l
  change ((pull j t).inc a.P).hom (frame j h l) -
    ((pull j t).inc a.P).hom (frame j h t) * frame j ((pull j t).inside a.P) l = 0
  rw [frame_nat,frame_nat]
  exact sub_eq_zero.mpr (frame_change j (h.restrict ((pull j t).inc a.P))
    ((pull j t).inside a.P) l)

def chartEquiv (a : Point z ⊤) (h : a.P.Inside (patch j i)) :
    (line j z).obj a ≃ₗ[a.R] a.R where
  toFun x := coord j z a x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := ⟨t • frame j h,Submodule.smul_mem _ t (frame_ker j z a h)⟩
  left_inv x := Subtype.ext (funext fun l => (eq_frame j z a h x l).symm)
  right_inv t := by
    change t * frame j h i = t
    rw [frame_self,mul_one]

def chartIso (i : Idx) :
    ((line j z).restrict (le_top : patch j i ≤ ⊤)).Iso (scalars z (patch j i)) where
  app a := chartEquiv j z (a.grow le_top) a.inside
  natural _ _ := rfl

theorem line_bundle : (line j z).Bundle 1 := by
  apply bundle_of_good
  intro t _
  obtain ⟨i,hi⟩ := cover j t
  exact le_good (F := line j z) le_top ((chartIso j z i).symm.bundle (scalar_bundle _ _)) hi

end ProjLine

end Twist

end
end ConjectureE.Gabber
