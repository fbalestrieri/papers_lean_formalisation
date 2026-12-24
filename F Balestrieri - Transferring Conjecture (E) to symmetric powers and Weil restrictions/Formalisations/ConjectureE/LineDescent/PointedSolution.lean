import ConjectureE.LineDescent.UnitDescent
import ConjectureE.SheafLift.AffineTests

/-! # A semi-invariant nonvanishing at a specified point -/

open CategoryTheory CategoryTheory.Limits Algebra.TensorProduct
open scoped TensorProduct
namespace ConjectureE.LineDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem pointed_solution [Module.Flat A B] (d : B ⊗[A] B) (h : Equation d) (hd : IsUnit d)
    (I : Ideal B) (hI : I ≠ ⊤) :
    ∃ b : B, b ∉ I ∧ right A B b = left A B b * d := by
  have he := Module.Flat.lTensor_exact B (LinearMap.exact_subtype_ker_map (diff d))
  obtain ⟨x,hx⟩ := (he d).mp (by rw [on_tensor]; exact sub_eq_zero.mpr h)
  by_contra! h0
  apply hI
  apply Ideal.eq_top_of_isUnit_mem _ _ (hd.map (lmul' A))
  rw [← hx]
  clear hx
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]; exact I.zero_mem
  | add x y hx hy => rw [map_add,map_add]; exact I.add_mem hx hy
  | tmul x y =>
    have hy := LinearMap.mem_ker.mp y.property
    rw [diff_apply,sub_eq_zero] at hy
    have e : y.val ∈ I := by_contra fun ne => h0 y.val ne hy
    rw [LinearMap.lTensor_tmul,Submodule.subtype_apply,lmul'_apply_tmul]
    exact I.mul_mem_left _ e

abbrev leftHom (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    CommRingCat.of B ⟶ CommRingCat.of (B ⊗[A] B) :=
  CommRingCat.ofHom (left A B).toRingHom

abbrev rightHom (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    CommRingCat.of B ⟶ CommRingCat.of (B ⊗[A] B) :=
  CommRingCat.ofHom (right A B).toRingHom

abbrev t12 (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    CommRingCat.of (B ⊗[A] B) ⟶ CommRingCat.of (B ⊗[A] (B ⊗[A] B)) :=
  CommRingCat.ofHom (p12 A B).toRingHom
abbrev t13 (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    CommRingCat.of (B ⊗[A] B) ⟶ CommRingCat.of (B ⊗[A] (B ⊗[A] B)) :=
  CommRingCat.ofHom (p13 A B).toRingHom
abbrev t23 (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    CommRingCat.of (B ⊗[A] B) ⟶ CommRingCat.of (B ⊗[A] (B ⊗[A] B)) :=
  CommRingCat.ofHom (p23 A B).toRingHom

theorem t_left : leftHom A B ≫ t12 A B = leftHom A B ≫ t13 A B := by
  apply CommRingCat.hom_ext
  ext x
  change p12 A B (x ⊗ₜ[A] 1) = p13 A B (x ⊗ₜ[A] 1)
  rw [p12,p13,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,map_one,map_one]

theorem t_middle : rightHom A B ≫ t12 A B = leftHom A B ≫ t23 A B := by
  apply CommRingCat.hom_ext
  ext x
  change p12 A B (1 ⊗ₜ[A] x) = p23 A B (x ⊗ₜ[A] 1)
  rw [p12,Algebra.TensorProduct.map_tmul,map_one]; rfl

theorem t_right : rightHom A B ≫ t13 A B = rightHom A B ≫ t23 A B := by
  apply CommRingCat.hom_ext
  ext x
  change p13 A B (1 ⊗ₜ[A] x) = p23 A B (1 ⊗ₜ[A] x)
  rw [p13,Algebra.TensorProduct.map_tmul,map_one]; rfl

theorem pointed_pushout {R S T U : CommRingCat.{0}}
    {a : R ⟶ S} {i j : S ⟶ T} {f g : T ⟶ U} (sq : IsPushout a a i j)
    (sq' : IsPushout j i f g) (k : T ⟶ U) (hk : i ≫ k = i ≫ f) (hk' : j ≫ k = j ≫ g)
    (ha : a.hom.Flat) (d : Tˣ) (hd : k.hom d = f.hom d * g.hom d)
    (I : Ideal S) (hI : I ≠ ⊤) :
    ∃ b : S, b ∉ I ∧ j.hom b = i.hom b * d.val := by
  letI : Algebra R S := a.hom.toAlgebra
  haveI : Module.Flat R S := RingHom.flat_algebraMap_iff.mp ha
  have ps : IsPushout a a (leftHom R S) (rightHom R S) :=
    CommRingCat.isPushout_tensorProduct R S S
  let l := sq.desc (leftHom R S) (rightHom R S) ps.w
  have il : i ≫ l = leftHom R S := sq.inl_desc ..
  have jl : j ≫ l = rightHom R S := sq.inr_desc ..
  have e : j ≫ l ≫ t12 R S = i ≫ l ≫ t23 R S := by
    rw [← Category.assoc,← Category.assoc,il,jl,t_middle]
  let m := sq'.desc _ _ e
  have fm : f ≫ m = l ≫ t12 R S := sq'.inl_desc ..
  have gm : g ≫ m = l ≫ t23 R S := sq'.inr_desc ..
  have km : k ≫ m = l ≫ t13 R S := by
    apply sq.hom_ext
    · rw [← Category.assoc,hk,Category.assoc,fm,← Category.assoc,← Category.assoc,il,t_left]
    · rw [← Category.assoc,hk',Category.assoc,gm,← Category.assoc,← Category.assoc,jl,t_right]
  have H := congrArg m.hom hd
  rw [map_mul] at H
  change (k ≫ m).hom d.val = (f ≫ m).hom d.val * (g ≫ m).hom d.val at H
  rw [km,fm,gm] at H
  obtain ⟨b,hb,h⟩ := pointed_solution (A := R) (B := S) (l.hom d.val)
    H (d.isUnit.map l.hom) I hI
  refine ⟨b,hb,?_⟩
  let r := ps.desc i j sq.w
  have er : l ≫ r = 𝟙 _ := by
    apply sq.hom_ext
    · rw [← Category.assoc,il,ps.inl_desc,Category.comp_id]
    · rw [← Category.assoc,jl,ps.inr_desc,Category.comp_id]
  have inj : Function.Injective l.hom := Function.LeftInverse.injective
    (g := r.hom) (fun x => ConcreteCategory.congr_hom er x)
  apply inj
  rw [map_mul]
  change (j ≫ l).hom b = (i ≫ l).hom b * _
  rw [il,jl]
  exact h

end
end ConjectureE.LineDescent
