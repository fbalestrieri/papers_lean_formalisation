import ConjectureE.EtaleFibre.GenericIdempotents

/-! # Transport on the fibre functor of finite étale algebras -/

open Polynomial
open scoped TensorProduct
namespace ConjectureE.EtaleFibre
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

/-- An object of the category of finite étale algebras over A. -/
structure Cover (A : Type) [CommRing A] where
  B : Type
  [ring : CommRing B]
  [algebra : Algebra A B]
  [finite : Module.Finite A B]
  [etale : Algebra.Etale A B]

attribute [instance] Cover.ring Cover.algebra Cover.finite Cover.etale

variable {A Ω E : Type} [CommRing A] [Field Ω] [Field E] [Algebra A Ω] [Algebra A E]

abbrev Points (C : Cover A) (Ω : Type) [Field Ω] [Algebra A Ω] := C.B →ₐ[A] Ω

instance finite_points (C : Cover A) : Finite (Points C Ω) := by
  let f (x : Points C Ω) : Ω ⊗[A] C.B →ₐ[Ω] Ω :=
    Algebra.TensorProduct.lift (AlgHom.id Ω Ω) x (fun _ _ => Commute.all _ _)
  apply Finite.of_injective f
  intro x y he
  ext b
  have H := DFunLike.congr_fun he (1 ⊗ₜ[A] b)
  simpa only [f,Algebra.TensorProduct.lift_tmul,_root_.map_one,one_mul] using H

/-- An étale path is a natural isomorphism of fibre functors. -/
structure Path (A Ω E : Type) [CommRing A] [Field Ω] [Field E] [Algebra A Ω] [Algebra A E] where
  transport : ∀ C : Cover A, Points C Ω ≃ Points C E
  naturality : ∀ (C D : Cover A) (f : C.B →ₐ[A] D.B) (x : Points D Ω),
    transport C (x.comp f) = (transport D x).comp f

def unitCover (A : Type) [CommRing A] : Cover A := ⟨A⟩

def product (C D : Cover A) : Cover A := by
  letI : Algebra.Etale A (C.B ⊗[A] D.B) := Algebra.Etale.comp A C.B _
  exact ⟨C.B ⊗[A] D.B⟩

theorem pair (C D : Cover A) (x : Points C Ω) (y : Points D Ω) :
    ∃ (T : Cover A) (z : Points T Ω) (f : C.B →ₐ[A] T.B) (g : D.B →ₐ[A] T.B),
      z.comp f = x ∧ z.comp g = y := by
  refine ⟨product C D,Algebra.TensorProduct.productMap x y,
    Algebra.TensorProduct.includeLeft,Algebra.TensorProduct.includeRight,?_,?_⟩
  · ext a
    change Algebra.TensorProduct.productMap x y (a ⊗ₜ[A] 1) = x a
    simp
  · ext b
    change Algebra.TensorProduct.productMap x y (1 ⊗ₜ[A] b) = y b
    simp

/-- Localize at the idempotent supplied by generic integral closure.
The localization is still finite and étale, so naturality applies. -/
theorem vanishing_cover [IsDomain A] [IsIntegrallyClosed A]
    (inj : Function.Injective (algebraMap A Ω)) (C : Cover A) (x : Points C Ω)
    {b : C.B} (hx : x b = 0) :
    ∃ (D : Cover A) (f : C.B →ₐ[A] D.B) (y : Points D Ω),
      y.comp f = x ∧ ∃ n : ℕ, f b ^ n = 0 := by
  obtain ⟨e,he,hx,n,hn⟩ := clopen_vanishing inj x hx
  let S := Localization.Away e
  let f := IsScalarTower.toAlgHom A C.B S
  letI : Module.Finite A S := Module.Finite.of_surjective f.toLinearMap
    (IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he)
  letI : Algebra.Etale C.B S := Algebra.Etale.of_isLocalizationAway e
  letI : Algebra.Etale A S := Algebra.Etale.comp A C.B S
  have unit : IsUnit (x.toRingHom e) := (show x e = 1 from hx) ▸ isUnit_one
  let y : S →ₐ[A] Ω := {
    IsLocalization.Away.lift e unit with
    commutes' := fun a => by
      rw [IsScalarTower.algebraMap_apply A C.B S]
      exact (IsLocalization.Away.lift_eq (S := S) e unit _).trans (x.commutes a) }
  refine ⟨⟨S⟩,f,y,AlgHom.ext (fun a => IsLocalization.Away.lift_eq _ unit a),n,?_⟩
  have u : IsUnit (f e) := IsLocalization.Away.algebraMap_isUnit e
  apply u.mul_right_inj.mp
  rw [mul_zero,← _root_.map_pow,← _root_.map_mul,hn,_root_.map_zero]

theorem Path.vanishes [IsDomain A] [IsIntegrallyClosed A] (T : Path A Ω E)
    (inj : Function.Injective (algebraMap A Ω)) (C : Cover A) (x : Points C Ω)
    {b : C.B} (hx : x b = 0) : T.transport C x b = 0 := by
  obtain ⟨D,f,y,rfl,n,hn⟩ := vanishing_cover inj C x hx
  rw [T.naturality,AlgHom.comp_apply]
  apply eq_zero_of_pow_eq_zero (n := n)
  rw [← _root_.map_pow,hn,_root_.map_zero]

end
end ConjectureE.EtaleFibre
