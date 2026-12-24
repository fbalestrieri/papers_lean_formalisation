import ConjectureE.ComparisonTheory.ScaleCoordinates
import ConjectureE.ComparisonTheory.LocalValue
import ConjectureE.ComparisonTheory.UniformSeparated
import ConjectureE.GeometricCohomology.Jets.Lower

/-! # Perturbation away from the distinguished point -/

namespace ConjectureE.ComparisonTheory.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open ConjectureE.Projection
variable {k A D : Type} [Field k] [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    {n : ℕ}

local notation "Poly" i:arg => MvPolynomial (Fin i) k
local notation "evals" => MvPolynomial.aeval (R := k)

variable {ι J : Type} [Fintype ι] [Fintype J]

open IsLocalRing
variable {L : Type} [CommRing L] [Algebra k L]

theorem to_away (f : A →ₐ[k] L) (hf : f.toRingHom.FormallyEtale) {b : A} (hb : IsUnit (f b)) :
    ∃ g : Localization.Away b →ₐ[k] L, g.toRingHom.FormallyEtale ∧
      ∀ a, g (algebraMap A (Localization.Away b) a) = f a := by
  let B := Localization.Away b
  let g : B →+* L := IsLocalization.Away.lift b (g := f.toRingHom) hb
  have he (a : A) : g (algebraMap A B a) = f a := IsLocalization.Away.lift_eq b hb a
  have hk (r : k) : g (algebraMap k B r) = algebraMap k L r := by
    rw [IsScalarTower.algebraMap_apply k A B,he,f.commutes]
  refine ⟨⟨g,hk⟩,?_,he⟩
  haveI : Algebra.FormallyEtale A B :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers b)
  apply RingHom.FormallyEtale.of_comp (f := algebraMap A B)
    (RingHom.formallyUnramified_algebraMap.mpr inferInstance)
  exact (show g.comp (algebraMap A B) = f.toRingHom from RingHom.ext he).symm ▸ hf

theorem perturb_value [Algebra.FiniteType k A] [CharZero k] [IsDomain A]
    (w : Fin n → A) (e : Fin n → k) (hd : ringKrullDim A = ↑n) (b : A) {d : A} (hd' : d ≠ 0) :
    ∃ c : Fin n → k, ∀ {L : Type} [CommRing L] [IsLocalRing L] [Algebra k L] (f : A →ₐ[k] L),
      f.toRingHom.FormallyEtale → IsUnit (f b) →
      (∀ i, f (perturb w b c i) - algebraMap k L (e i) ∈ maximalIdeal L) →
      IsUnit (f d) ∧ (evals (f ∘ perturb w b c)).toRingHom.FormallyEtale := by
  by_cases hb : b = 0
  · exact ⟨0,fun _ _ h => (h.ne_zero (by rw [hb,map_zero])).elim⟩
  let B := Localization.Away b
  let j := algebraMap A B
  haveI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B
    (powers_le_nonZeroDivisors_of_noZeroDivisors hb)
  have he : j d ≠ 0 := (map_ne_zero_iff j
    (IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hb))).mpr hd'
  let x (i : Fin n) : B := IsLocalization.Away.invSelf b * j (w i - algebraMap k A (e i))
  have hx (i : Fin n) : j b * x i = j (w i - algebraMap k A (e i)) := by
    unfold x j
    rw [← mul_assoc,IsLocalization.Away.mul_invSelf,one_mul]
  obtain ⟨c,hc⟩ := local_value (k := k) x ((GeometricCohomology.Jet.away_dim k hb).trans hd) he
  refine ⟨c,fun {L} _ _ _ f hf h h₀ => ?_⟩
  obtain ⟨g,hg,hgf⟩ := to_away f hf h
  have hw (i : Fin n) : f (perturb w b c i) - algebraMap k L (e i) =
      f b * (g (x i) - algebraMap k L (c i)) := by
    have H := congrArg g (hx i)
    unfold j at H
    rw [map_mul,hgf,hgf,map_sub,f.commutes] at H
    rw [perturb,map_sub,map_mul,f.commutes,mul_sub,H]
    ring
  have hm (i : Fin n) : g (x i) - algebraMap k L (c i) ∈ maximalIdeal L := by
    apply (Submodule.smul_mem_iff_of_isUnit (maximalIdeal L) h).mp
    rw [smul_eq_mul]
    rw [← hw]
    exact h₀ i
  obtain ⟨hu,het⟩ := hc g hg hm
  rw [hgf] at hu
  exact ⟨hu,scale (g ∘ x) _ het (f b) h c e hm (fun i => sub_eq_iff_eq_add.mp (hw i))⟩

end
end ConjectureE.ComparisonTheory.Projection
