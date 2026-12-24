import ConjectureE.BrauerGeometry.GaloisDescent
import ConjectureE.BrauerGeometry.GaloisLift
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAlgebraicClosureDegree

/-! # Descent of the scalar discrepancy from the absolute Galois action -/

open Module MvPolynomial
namespace ConjectureE.Gabber.Param.Veronese
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] {m d n : ℕ}
    {ι : Type} {G : Fin (d+1) → MvPolynomial (Fin (m+1)) L}

variable {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    {T : Gal(Ω/F) → (Fin (m+1) → Ω) → (Fin (m+1) → Ω)}
    {U : Gal(L/F) → (Fin (m+1) → L) → (Fin (m+1) → L)}

omit [IsScalarTower F L Ω] in
theorem Family.scale_of_lift (H : Family G n)
    {σ : Gal(Ω/F)} {τ : Gal(L/F)}
    (hσ : ∀ a : L, σ (algebraMap L Ω a) = algebraMap L Ω (τ a))
    (hu : ∀ x, algebraMap L Ω ∘ U τ x = T σ (algebraMap L Ω ∘ x))
    (a : Ωˣ) (he : ∀ x i, values G (algebraMap L Ω) (T σ x) i =
      a.val * σ (values G (algebraMap L Ω) x i)) :
    ∃ b : Lˣ, ∀ x i, eval (U τ x) (G i) = b.val * τ (eval x (G i)) := by
  let e := algebraMap L Ω
  have E (x : Fin (m+1) → L) (i : Fin (d+1)) :
      e (eval x (G i)) = values G e (e ∘ x) i :=
    map_eval₂Hom (RingHom.id L) x e (G i)
  have he' (x : Fin (m+1) → L) (i : Fin (d+1)) :
      e (eval (U τ x) (G i)) = a.val * e (τ (eval x (G i))) := by
    rw [E,hu,he,← E,hσ]
  let w : Fin (m+1) → L := 1
  obtain ⟨i,hi⟩ := H.basepoint_free w one_ne_zero
  have ne : e (τ (eval w (G i))) ≠ 0 := (map_ne_zero e).mpr ((map_ne_zero τ).mpr hi)
  let b := eval (U τ w) (G i) / τ (eval w (G i))
  have hb : e b = a.val := by
    unfold b
    rw [map_div₀,he',mul_div_cancel_right₀ _ ne]
  have hb' : b ≠ 0 := (map_ne_zero e).mp (hb.symm ▸ a.ne_zero)
  refine ⟨Units.mk0 b hb',fun x j => e.injective ?_⟩
  rw [map_mul,Units.val_mk0,hb,he']

/-- Descent from a semilinear action of the absolute Galois group that
is entrywise on the subgroup fixing the field of definition. -/
theorem Family.descend_closure [CharZero F] [FiniteDimensional F L] [IsGalois F L]
    [IsAlgClosure L Ω] (H : Family G n) (hfull : Full G n)
    (T : Gal(Ω/F) → (Fin (m+1) → Ω) → (Fin (m+1) → Ω)) (h : Semilinear T)
    (hidL : ∀ (σ : Gal(Ω/F)), (∀ a : L, σ (algebraMap L Ω a) = algebraMap L Ω a) →
      ∀ x, T σ x = σ ∘ x)
    (he : ∀ σ, ∃ a : Ωˣ, ∀ x i, values G (algebraMap L Ω) (T σ x) i =
      a.val * σ (values G (algebraMap L Ω) x i)) :
    ∃ D : Fin (d+1) → MvPolynomial (Fin (m+1)) F, Family D n ∧
      ∀ (K : Type) [Field K] (φ : L →+* K) (z : Fin (d+1) → K),
        ImageVector G φ z ↔ ImageVector D (φ.comp (algebraMap F L)) z := by
  haveI := Algebra.charZero_of_charZero F L
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed L
  haveI : Algebra.IsAlgebraic L Ω := IsAlgClosure.isAlgebraic
  haveI := Algebra.IsAlgebraic.trans F L Ω
  haveI : IsGalois L Ω := IsGalois.mk
  obtain ⟨U,hU,hu⟩ := h.restrict hidL
  refine H.descend hfull U hU.id hU.comp hU.add hU.smul ?_
  intro τ
  obtain ⟨a,ha⟩ := he (τ.liftNormal Ω)
  exact H.scale_of_lift (τ.liftNormal_commutes Ω) (hu _ _ (τ.liftNormal_commutes Ω)) a ha

end
end ConjectureE.Gabber.Param.Veronese
