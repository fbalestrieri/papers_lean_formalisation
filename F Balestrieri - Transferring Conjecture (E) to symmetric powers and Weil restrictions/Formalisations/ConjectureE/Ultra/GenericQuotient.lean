import ConjectureE.Ultra.TensorSpecialization

/-! # Transcendence of a rational function detected by specialisation -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {K A E : Type} [Field K] [Infinite K] [CommRing A] [Field E]

theorem quotient_generic (j : K →+* A) (f : A →+* E) (hf : Function.Injective f)
    (a b : A) (h : ∀ t : K, ∃ g : A →+* K, g.comp j = RingHom.id _ ∧ g a = 1 ∧ g b = t) :
    f a ≠ 0 ∧ Function.Injective (eval₂RingHom (f.comp j) (f b / f a)) := by
  have ha : f a ≠ 0 := by
    obtain ⟨g,_,hg,_⟩ := h 0
    intro hz
    rw [hf (hz.trans (map_zero f).symm),map_zero] at hg
    exact zero_ne_one hg
  refine ⟨ha,?_⟩
  let T := Localization.Away a
  let i := algebraMap A T
  let q := i b * IsLocalization.Away.invSelf (S := T) a
  have e : q * i a = i b := by
    dsimp only [q,i]
    rw [mul_assoc,mul_comm (IsLocalization.Away.invSelf _),IsLocalization.Away.mul_invSelf,mul_one]
  let φ : T →+* E := IsLocalization.Away.lift a (isUnit_iff_ne_zero.mpr ha)
  have he (v) : φ (i v) = f v := IsLocalization.Away.lift_eq _ _ _
  have hi : Function.Injective φ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨⟨u,v⟩,hu⟩ := IsLocalization.surj (Submonoid.powers a) z
    change z * i v = i u at hu
    have hu' : u = 0 := by
      apply hf
      rw [← he,← hu,map_mul,hz,zero_mul,map_zero]
    apply (IsLocalization.map_units T v).mul_left_eq_zero.mp
    rw [hu,hu',map_zero]
  have hφ : φ.comp (i.comp j) = f.comp j := RingHom.ext fun x => he (j x)
  have hq : φ q = f b / f a := (eq_div_iff ha).mpr (by rw [← he,← map_mul,e,he])
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  change eval₂ (f.comp j) (f b / f a) p = 0 at hp
  have hz : eval₂ (i.comp j) q p = 0 := by
    apply hi
    rw [hom_eval₂,hφ,hq,hp,map_zero]
  apply Polynomial.funext
  intro t
  obtain ⟨g,hg,hga,hgb⟩ := h t
  let ψ : T →+* K := IsLocalization.Away.lift a (show IsUnit (g a) by rw [hga]; exact isUnit_one)
  have hψ (v) : ψ (i v) = g v := IsLocalization.Away.lift_eq _ _ _
  have hj : ψ.comp (i.comp j) = RingHom.id K :=
    (RingHom.ext fun x => hψ (j x)).trans hg
  have ht : ψ q = t := by
    rw [← mul_one (ψ q),← hga,← hψ,← map_mul,e,hψ,hgb]
  have H := congrArg ψ hz
  rw [hom_eval₂,hj,ht,eval₂_id,map_zero] at H
  rw [H,eval_zero]

end
end ConjectureE.Ultra
