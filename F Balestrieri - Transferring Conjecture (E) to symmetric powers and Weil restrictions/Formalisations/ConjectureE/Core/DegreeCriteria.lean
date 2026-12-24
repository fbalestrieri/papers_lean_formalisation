import ConjectureE.Adelic.UniformEvaluation

/-! # The degree comparison via pairs of field-valued points -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField
namespace ConjectureE
open ZeroCycle Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 290000
set_option maxRecDepth 3500

variable {M : Type*} [AddCommGroup M] (d : M →+ ℤ) {n m : ℕ}

theorem injective_degree_iff (z : M) (hz : d z = 1) :
    Function.Injective (reduceMap (dvd_refl n) d) ↔
      ∀ a : M, ModN.mkQ n a = d a • ModN.mkQ n z := by
  constructor
  · intro h a
    apply h
    rw [map_zsmul,reduceMap_mkQ,reduceMap_mkQ,hz,← map_zsmul,smul_eq_mul,mul_one]
  · intro h x y e
    obtain ⟨a,rfl⟩ : ∃ a : M, ModN.mkQ n a = x := Submodule.Quotient.mk_surjective _ _
    obtain ⟨b,rfl⟩ : ∃ b : M, ModN.mkQ n b = y := Submodule.Quotient.mk_surjective _ _
    change ModN.mkQ n (d a) = ModN.mkQ n (d b) at e
    have H := congrArg (reduceMap (dvd_refl n) (zmultiplesHom M z)) e
    rw [reduceMap_mkQ,reduceMap_mkQ] at H
    rw [h a,h b,← map_zsmul,← map_zsmul]
    exact H

theorem injective_degree_mul (hn : 0 < n)
    (a : Function.Injective (reduceMap (dvd_refl n) d))
    (b : Function.Injective (reduceMap (dvd_refl m) d)) :
    Function.Injective (reduceMap (dvd_refl (n*m)) d) := by
  intro u v e
  obtain ⟨x,rfl⟩ : ∃ x : M, ModN.mkQ (n*m) x = u := Submodule.Quotient.mk_surjective _ _
  obtain ⟨y,rfl⟩ : ∃ y : M, ModN.mkQ (n*m) y = v := Submodule.Quotient.mk_surjective _ _
  change ModN.mkQ (n*m) (d x) = ModN.mkQ (n*m) (d y) at e
  obtain ⟨t,ht⟩ := (mkQ_eq_iff _ _ _).mp e
  rw [mul_smul] at ht
  have H := a (show reduceMap (dvd_refl n) d (ModN.mkQ n x) =
      reduceMap (dvd_refl n) d (ModN.mkQ n y) from (mkQ_eq_iff _ _ _).mpr ⟨_,ht⟩)
  obtain ⟨s,hs⟩ := (mkQ_eq_iff _ _ _).mp H
  have hd : d s = m • t := by
    rw [← map_sub,hs,map_nsmul,nsmul_eq_mul,nsmul_eq_mul n] at ht
    exact mul_left_cancel₀ (Int.natCast_pos.mpr hn).ne' ht
  have H' := b (show reduceMap (dvd_refl m) d (ModN.mkQ m s) =
      reduceMap (dvd_refl m) d (ModN.mkQ m 0) from
        (mkQ_eq_iff _ _ _).mpr ⟨t,by rw [map_zero,sub_zero]; exact hd⟩)
  obtain ⟨r,hr⟩ := (mkQ_eq_iff _ _ _).mp H'
  rw [sub_zero] at hr
  exact (mkQ_eq_iff _ _ _).mpr ⟨r,by rw [hs,hr,mul_smul]⟩

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ space K) [IsProper q]

namespace CH0

/-- Only the pushforwards are compared. The field of definition of
the two points is allowed to be any common finite extension. -/
def ConstantNorms (n : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] [Module.Finite K E]
    (x y : space E ⟶ X) (hx : x ≫ q = toBase K E) (hy : y ≫ q = toBase K E),
    ModN.mkQ n (mk q (fieldCycle q x hx)) = ModN.mkQ n (mk q (fieldCycle q y hy))

theorem injective_iff_norms (w : space K ⟶ X) (hw : w ≫ q = 𝟙 _) :
    Function.Injective (reduceMap (dvd_refl n) (degree q)) ↔ ConstantNorms q n := by
  constructor
  · intro h E _ _ _ x y hx hy
    apply h
    change ModN.mkQ n (ZeroCycle.degree q (fieldCycle q x hx)) =
      ModN.mkQ n (ZeroCycle.degree q (fieldCycle q y hy))
    rw [degree_fieldCycle,degree_fieldCycle]
  · intro H
    rw [injective_degree_iff _ (mk q (sectionCycle q w hw)) (degree_sectionCycle _ _ _)]
    apply degree_formula
    intro x
    let E := X.residueField x.val
    letI : Algebra K E := (residueMap q x.val).toAlgebra
    letI : Module.Finite K E := residueMap_finite q x
    have e := H E _ (toBase K E ≫ w) (residue_over_base q x) (by rw [Category.assoc,hw,Category.comp_id])
    rw [section_over_extension,map_nsmul,map_nsmul] at e
    rw [← fieldCycle_residue q x,degree_fieldCycle,Nat.cast_smul_eq_nsmul]
    exact e

theorem degree_surjective (n : ℕ) (w : space K ⟶ X) (hw : w ≫ q = 𝟙 _) :
    Function.Surjective (reduceMap (dvd_refl n) (degree q)) := by
  intro u
  obtain ⟨x,rfl⟩ : ∃ x : ℤ, ModN.mkQ n x = u := Submodule.Quotient.mk_surjective _ _
  refine ⟨ModN.mkQ n (x • mk q (sectionCycle q w hw)),?_⟩
  rw [reduceMap_mkQ,map_zsmul,show degree q (mk q _) = 1 from degree_sectionCycle q w hw,
    smul_eq_mul,mul_one]

end CH0

end
end ConjectureE
