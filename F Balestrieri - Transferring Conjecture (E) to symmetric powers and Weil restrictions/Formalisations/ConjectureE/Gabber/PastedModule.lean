import ConjectureE.Gabber.GluedProjection
import ConjectureE.Gabber.MarkedModules

/-! # Gluing along an intersection of two principal opens -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open scoped TensorProduct
open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

namespace OpenPair
variable {x y : R}

/-- The two restrictions take values in the same module on the overlap. -/
structure Datum (x y : R) where
  M : ModObj (Left x)
  N : ModObj (Left y)
  P : ModObj (Both x y)
  left : M → P
  right : N → P
  lc : Cartesian (fst x y).toRingHom left
  rc : Cartesian (snd x y).toRingHom right

namespace Datum

variable (D : Datum x y)

def pairs : letI := Module.compHom D.M.obj (algebraMap R (Left x))
    letI := Module.compHom D.N.obj (algebraMap R (Left y))
    Submodule R (D.M × D.N) := by
  letI := Module.compHom D.M.obj (algebraMap R (Left x))
  letI := Module.compHom D.N.obj (algebraMap R (Left y))
  refine { carrier := {u | D.left u.1 = D.right u.2}
           zero_mem' := D.lc.lin.zero.trans D.rc.lin.zero.symm
           add_mem' := ?_, smul_mem' := ?_ }
  · intro a b ha hb
    change D.left (a.1+b.1) = D.right (a.2+b.2)
    rw [D.lc.lin.add,D.rc.lin.add,show D.left a.1 = _ from ha,show D.left b.1 = _ from hb]
  · intro r a h
    change D.left (algebraMap R (Left x) r • a.1) = D.right (algebraMap R (Left y) r • a.2)
    rw [D.lc.lin.smul,D.rc.lin.smul,show D.left a.1 = _ from h]
    exact congrArg (· • D.right a.2) (((fst x y).commutes r).trans ((snd x y).commutes r).symm)

def glue : ModObj R :=
  letI := Module.compHom D.M.obj (algebraMap R (Left x))
  letI := Module.compHom D.N.obj (algebraMap R (Left y))
  mods R D.pairs

def first (p : D.glue) : D.M := p.val.1
def second (p : D.glue) : D.N := p.val.2
theorem agree (p : D.glue) : D.left (D.first p) = D.right (D.second p) := p.property
def mkPair (m : D.M) (n : D.N) (h : D.left m = D.right n) : D.glue := ⟨(m,n),h⟩

theorem ext (p q : D.glue) (h : D.first p = D.first q) (e : D.second p = D.second q) : p = q :=
  Subtype.ext (Prod.ext h e)

theorem left_linear : LinearOver (algebraMap R (Left x)) D.first :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem right_linear : LinearOver (algebraMap R (Left y)) D.second :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem first_cart : Cartesian (algebraMap R (Left x)) D.first := by
  letI : Algebra (Left x) (Both x y) := (fst x y).toAlgebra
  letI : Algebra (Left y) (Both x y) := (snd x y).toAlgebra
  haveI : IsScalarTower R (Left x) (Both x y) :=
    IsScalarTower.of_algebraMap_eq' (fst x y).comp_algebraMap.symm
  haveI : IsScalarTower R (Left y) (Both x y) :=
    IsScalarTower.of_algebraMap_eq' (snd x y).comp_algebraMap.symm
  haveI := snd_local x y
  exact Cartesian.projection (A := Both x y) x D.left_linear D.right_linear
    (u := D.left) (v := D.right) D.lc.lin D.rc D.agree
    (fun m n h => ⟨D.mkPair m n h,rfl,rfl⟩) D.ext

theorem second_cart : Cartesian (algebraMap R (Left y)) D.second := by
  letI : Algebra (Left x) (Both x y) := (fst x y).toAlgebra
  letI : Algebra (Left y) (Both x y) := (snd x y).toAlgebra
  haveI : IsScalarTower R (Left x) (Both x y) :=
    IsScalarTower.of_algebraMap_eq' (fst x y).comp_algebraMap.symm
  haveI : IsScalarTower R (Left y) (Both x y) :=
    IsScalarTower.of_algebraMap_eq' (snd x y).comp_algebraMap.symm
  haveI := fst_local x y
  exact Cartesian.projection (A := Both x y) y D.right_linear D.left_linear
    (u := D.right) (v := D.left) D.rc.lin D.lc (fun p => (D.agree p).symm)
    (fun n m h => ⟨D.mkPair m n h.symm,rfl,rfl⟩) (fun p q h e => D.ext p q e h)

end Datum

end OpenPair

end
end ConjectureE.Gabber
