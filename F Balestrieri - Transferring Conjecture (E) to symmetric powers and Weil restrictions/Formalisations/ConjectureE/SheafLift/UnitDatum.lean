import ConjectureE.SheafLift.AffineLifting
import ConjectureE.LineDescent.UnitDescent

/-! # The multiplicative descent datum of a local lift -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal LineDescent
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

abbrev fst : B →ₐ[R] B ⊗[A] B := (left A B).restrictScalars R
abbrev snd : B →ₐ[R] B ⊗[A] B := (right A B).restrictScalars R

theorem fst_snd : (fst R A B).comp (incl R A B) = (snd R A B).comp (incl R A B) := by
  ext x
  exact ((left A B).commutes x).trans ((right A B).commutes x).symm

variable [Algebra.Etale R B]

abbrev insertUnit (x : Bˣ) : Sec (mid (gm R)) (test R B) :=
  atTest (Injective.ι (gm R)) _ (unit R B x)

theorem insertUnit_injective : Function.Injective (insertUnit R B) :=
  (atTest_injective _ _).comp (unit_bijective R B).injective

theorem insertUnit_mul (x y : Bˣ) :
    insertUnit R B (x*y) = insertUnit R B x + insertUnit R B y := by
  rw [insertUnit,unit_mul,map_add]

variable {R A B} {D : Type} [CommRing D] [Algebra R D] [Algebra.Etale R D]

abbrev unitMap (g : B →ₐ[R] D) := Units.map g.toRingHom.toMonoidHom

theorem res_insertUnit (f : B →ₐ[R] D) (x : Bˣ) :
    res (mid (gm R)) (arrow f) (insertUnit R B x) = insertUnit R D (unitMap f x) := by
  rw [insertUnit,← natural,res_unit]

theorem difference {x y : Sec (mid (gm R)) (test R B)}
    (h : atTest (proj (gm R)) _ x = atTest (proj (gm R)) _ y) :
    ∃ b : Bˣ, insertUnit R B b = x-y := by
  obtain ⟨z,hz⟩ := exact_at (gm R) _ (x-y) (by rw [map_sub,h,sub_self])
  obtain ⟨b,rfl⟩ := (unit_bijective R B).surjective z
  exact ⟨b,hz⟩

variable [Algebra.Etale R A] [Algebra.Etale A B]

local instance tensorEtale : Algebra.Etale R (B ⊗[A] B) := Algebra.Etale.comp R B _

def Datum (A : Type) [CommRing A] [Algebra R A] [Algebra A B] [IsScalarTower R A B]
    [Algebra.Etale A B] (x : Sec (mid (gm R)) (test R B)) (d : (B ⊗[A] B)ˣ) : Prop :=
  insertUnit R _ d = res (mid (gm R)) (arrow (snd R A B)) x -
    res (mid (gm R)) (arrow (fst R A B)) x

theorem datum {z : Sec (nextObj (gm R)) (test R A)} {x : Sec (mid (gm R)) (test R B)}
    (h : atTest (proj (gm R)) _ x = res _ (arrow (incl R A B)) z) :
    ∃ d, Datum A x d := by
  apply difference
  rw [natural,natural,h,res_comp,res_comp,arrow_comp,arrow_comp,fst_snd]

omit [Algebra.Etale R A]

variable {x : Sec (mid (gm R)) (test R B)} {d : (B ⊗[A] B)ˣ}

theorem Datum.apply_map (h : Datum A x d) (g : B ⊗[A] B →ₐ[R] D) :
    insertUnit R D (unitMap (R := R) (B := B ⊗[A] B) (D := D) g d) = res (mid (gm R)) (arrow (g.comp (snd R A B))) x -
      res (mid (gm R)) (arrow (g.comp (fst R A B))) x := by
  rw [← res_insertUnit,show insertUnit R _ d = _ from h,map_sub,res_comp,res_comp,arrow_comp,arrow_comp]

theorem Datum.equation (h : Datum A x d) : Equation d.val := by
  let C := B ⊗[A] (B ⊗[A] B)
  haveI : Algebra.Etale A (B ⊗[A] B) := Algebra.Etale.comp A B _
  haveI : Algebra.Etale R C := Algebra.Etale.comp R B _
  let f : B ⊗[A] B →ₐ[R] C := (p12 A B).restrictScalars R
  let g : B ⊗[A] B →ₐ[R] C := (p13 A B).restrictScalars R
  let l : B ⊗[A] B →ₐ[R] C := (p23 A B).restrictScalars R
  have e₁ : f.comp (fst R A B) = g.comp (fst R A B) := by
    ext a
    change p12 A B (a ⊗ₜ[A] 1) = p13 A B (a ⊗ₜ[A] 1)
    rw [p12,p13,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,map_one,map_one]
  have e₂ : f.comp (snd R A B) = l.comp (fst R A B) := by
    ext a
    change p12 A B (1 ⊗ₜ[A] a) = p23 A B (a ⊗ₜ[A] 1)
    rw [p12,Algebra.TensorProduct.map_tmul,map_one]; rfl
  have e₃ : l.comp (snd R A B) = g.comp (snd R A B) := by
    ext a
    change p23 A B (1 ⊗ₜ[A] a) = p13 A B (1 ⊗ₜ[A] a)
    rw [p13,Algebra.TensorProduct.map_tmul,map_one]; rfl
  have he : unitMap (R := R) (B := B ⊗[A] B) (D := C) g d = unitMap (R := R) (B := B ⊗[A] B) (D := C) f d * unitMap (R := R) (B := B ⊗[A] B) (D := C) l d := by
    apply insertUnit_injective R C
    rw [insertUnit_mul,h.apply_map,h.apply_map,h.apply_map,e₁,e₂,e₃]
    abel
  exact congrArg Units.val he

/-- Compute the difference on a common refinement on which a chosen
semi-invariant becomes invertible. -/
theorem Datum.pair (h : Datum A x d) (f g : B →ₐ[R] D)
    (e : f.comp (incl R A B) = g.comp (incl R A B)) {b : B}
    (hb : right A B b = left A B b * d.val)
    (v w : Dˣ) (hv : (v : D) = f b) (hw : (w : D) = g b) :
    res (mid (gm R)) (arrow g) x - res (mid (gm R)) (arrow f) x =
      insertUnit R D w - insertUnit R D v := by
  letI : Algebra A D := (f.comp (incl R A B)).toRingHom.toAlgebra
  haveI : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq'
    (f.comp (incl R A B)).comp_algebraMap.symm
  let F : B →ₐ[A] D := ⟨f.toRingHom,fun _ => rfl⟩
  let G : B →ₐ[A] D := ⟨g.toRingHom,fun a => DFunLike.congr_fun e.symm a⟩
  let l := (Algebra.TensorProduct.productMap F G).restrictScalars R
  have hl (a : B) : l (left A B a) = f a := by
    change Algebra.TensorProduct.productMap F G (a ⊗ₜ[A] 1) = F a
    simp
  have hr (a : B) : l (right A B a) = g a := by
    change Algebra.TensorProduct.productMap F G (1 ⊗ₜ[A] a) = G a
    simp
  have hu : w = v * unitMap (R := R) (B := B ⊗[A] B) (D := D) l d := by
    apply Units.ext
    change w.val = v.val * l d.val
    rw [hv,hw,← hr,hb,map_mul,hl]
  have he := h.apply_map l
  rw [show l.comp (fst R A B) = f from AlgHom.ext hl,
    show l.comp (snd R A B) = g from AlgHom.ext hr] at he
  rw [← he,hu,insertUnit_mul,add_sub_cancel_left]

end
end ConjectureE.SheafLift
