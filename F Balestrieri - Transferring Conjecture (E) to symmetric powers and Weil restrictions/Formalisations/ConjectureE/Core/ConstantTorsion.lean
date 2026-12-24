import ConjectureE.Adelic.BrauerManin

/-! # Torsion in the quotient by constant classes -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE
open ZeroCycle Brauer Lifting
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

/-- Correct a finite family of local roots at one finite place. Truncating
to the support of the given field class avoids a support hypothesis on
the family of roots. -/
theorem Lifting.FieldSequence.divides {V A : Type} {L : V → Type} [∀ v, AddCommGroup (L v)]
    [AddCommGroup A] {D : Degrees L} {I : V → A →+ QModZ} (H : FieldSequence D I)
    (a : A) (n : ℕ) (u : V → QModZ)
    (hr : ∀ v ∈ D.real, (2 : ℕ) • u v = 0)
    (hc : ∀ v, v ∉ D.fin → v ∉ D.real → u v = 0)
    (hu : ∀ v, n • u v = I v a) : ∃ b : A, n • b = a := by
  classical
  obtain ⟨w,hw⟩ := D.inhabited
  let f (v : V) := if I v a = 0 then 0 else u v
  have hf : Function.HasFiniteSupport f := by
    apply (H.support a).subset
    exact fun v hv h => hv (if_pos h)
  have he (v : V) : n • f v = I v a := by
    by_cases h : I v a = 0
    · simp [f,h]
    · rw [show f v = _ from if_neg h,hu]
  let g (v : V) := if v = w then ∑ᶠ i, f i else 0
  have hg : Function.support g ⊆ {w} := fun v hv => by_contra fun h => hv (if_neg h)
  have hs : (∑ᶠ i, g i) = ∑ᶠ i, f i := by
    rw [finsum_eq_sum_of_support_subset g (s := {w}) (by simpa using hg)]
    simp [g]
  have hg' : Function.HasFiniteSupport g := (Set.finite_singleton _).subset hg
  have sum : (∑ᶠ v, (f v - g v)) = 0 := by rw [finsum_sub_distrib hf hg',hs,sub_self]
  have hreal (v : V) (hv : v ∈ D.real) : (2 : ℕ) • (f v - g v) = 0 := by
    have e : v ≠ w := fun h => H.separate _ hw (h ▸ hv)
    simp only [f,g,if_neg e,sub_zero]
    split
    · exact smul_zero _
    · exact hr v hv
  have hcomplex (v : V) (h₁ : v ∉ D.fin) (h₂ : v ∉ D.real) : f v - g v = 0 := by
    have e : v ≠ w := fun h => h₁ (h.symm ▸ hw)
    simp [f,g,e,hc v h₁ h₂]
  obtain ⟨b,hb⟩ := H.exact (fun v => f v - g v) (hf.sub hg') hreal hcomplex sum
  refine ⟨b,sub_eq_zero.mp (H.injective _ fun v => ?_)⟩
  have ng : n • g v = 0 := by
    by_cases h : v = w
    · rw [show g v = _ from if_pos h,smul_finsum' n hf]
      simp only [he,H.reciprocity]
    · rw [show g v = _ from if_neg h,smul_zero]
  rw [map_sub,map_nsmul,hb,smul_sub,he,ng,sub_zero,sub_self]

end
end ConjectureE
