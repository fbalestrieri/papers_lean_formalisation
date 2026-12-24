import ConjectureE.GeometricCohomology.CochainMap
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective

/-! # Integral lifts of singular cochains -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Cohomology

open CategoryTheory AlgebraicTopology

variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}

open CategoryTheory.Limits SimplexCategory

theorem singular_projective (X : TopCat.{0}) (n : ℕ) :
    Module.Projective ℤ ((chains X).X n) := by
  refine @ModuleCat.projective_of_module_projective ℤ _ _ inferInstance ?_
  change CategoryTheory.Projective (∐ fun _ : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n)) => ModuleCat.of ℤ ℤ)
  haveI : CategoryTheory.Projective (ModuleCat.of ℤ ℤ) :=
    ModuleCat.projective_of_categoryTheory_projective _
  infer_instance

abbrev reduceCochain (ℓ : ℕ) := cochainMap (𝟙 C) (Int.castRingHom (ZMod ℓ)) n

theorem lift_cochain {ℓ : ℕ} [Module.Projective ℤ (C.X n)] (x : Cochain C (ZMod ℓ) n) :
    ∃ a : Cochain C ℤ n, reduceCochain ℓ a = x := by
  obtain ⟨a,h⟩ := Module.projective_lifting_property
    (Int.castRingHom (ZMod ℓ)).toIntAlgHom.toLinearMap x ZMod.intCast_surjective
  exact ⟨a,h⟩

theorem divide_cochain {ℓ : ℕ} (hℓ : ℓ ≠ 0) {x : Cochain C ℤ n}
    (h : reduceCochain ℓ x = 0) :
    ∃ y : Cochain C ℤ n, x = (ℓ : ℤ) • y := by
  have he (z : C.X n) : (ℓ : ℤ) ∣ x z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (DFunLike.congr_fun h z)
  choose f hf using he
  have hn : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ
  let y : Cochain C ℤ n := {
    toFun := f
    map_smul' c z := by
      apply mul_left_cancel₀ hn
      change _ = _ * (c * f z)
      rw [← hf,LinearMap.map_smul,hf z]
      exact mul_left_comm ..
    map_add' a b := by
      apply mul_left_cancel₀ hn
      rw [mul_add,← hf,← hf,← hf,map_add] }
  exact ⟨y,LinearMap.ext hf⟩

theorem cancel_cochain {ℓ : ℕ} (hℓ : ℓ ≠ 0) {x : Cochain C ℤ n}
    (h : (ℓ : ℤ) • x = 0) : x = 0 := by
  ext z
  have he : (ℓ : ℤ) * x z = 0 := DFunLike.congr_fun h z
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hℓ)

end Node.Cohomology

end
end ConjectureE.GeometricCohomology
