import ConjectureE.BrauerGeometry.GaloisBasis

/-! # Lifting semilinear data through the absolute Galois group -/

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
    {T : Gal(Ω/F) → (ι → Ω) → (ι → Ω)}

namespace Semilinear
variable (h : Semilinear T)
    (hidL : ∀ (σ : Gal(Ω/F)), (∀ a : L, σ (algebraMap L Ω a) = algebraMap L Ω a) → ∀ x, T σ x = σ ∘ x)
include h hidL

omit [Algebra F L] [IsScalarTower F L Ω] in
theorem equal_lifts {σ τ : Gal(Ω/F)} (he : ∀ a : L, σ (algebraMap L Ω a) = τ (algebraMap L Ω a))
    (x : ι → L) : T σ (algebraMap L Ω ∘ x) = T τ (algebraMap L Ω ∘ x) := by
  have E (a : L) : (τ⁻¹ * σ) (algebraMap L Ω a) = algebraMap L Ω a := by
    rw [AlgEquiv.mul_apply,he,← AlgEquiv.mul_apply,inv_mul_cancel]
    rfl
  have H : T (τ⁻¹ * σ) (algebraMap L Ω ∘ x) = algebraMap L Ω ∘ x :=
    (hidL _ E _).trans (funext fun i => E (x i))
  calc
    _ = T (τ * (τ⁻¹ * σ)) (algebraMap L Ω ∘ x) := by rw [mul_inv_cancel_left]
    _ = _ := by rw [h.comp,H]

theorem over_fixed [IsGalois L Ω] {σ : Gal(Ω/F)} {τ : Gal(L/F)}
    (he : ∀ a : L, σ (algebraMap L Ω a) = algebraMap L Ω (τ a)) (x : ι → L) :
    ∃ y : ι → L, algebraMap L Ω ∘ y = T σ (algebraMap L Ω ∘ x) := by
  have E (i : ι) : T σ (algebraMap L Ω ∘ x) i ∈ Set.range (algebraMap L Ω) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro ρ
    let r := ρ.restrictScalars F
    have H (a : L) : r (algebraMap L Ω a) = algebraMap L Ω a := ρ.commutes a
    have eq (a : L) : (r * σ) (algebraMap L Ω a) = σ (algebraMap L Ω a) := by
      rw [AlgEquiv.mul_apply,he,H]
    have hh := h.equal_lifts hidL eq x
    rw [h.comp,hidL _ H] at hh
    exact congrFun hh i
  choose y hy using E
  exact ⟨y,funext hy⟩

/-- The descended action and its compatibility with every lift. -/
theorem restrict [_root_.Normal F Ω] [IsGalois L Ω] :
    ∃ U : Gal(L/F) → (ι → L) → (ι → L), Semilinear U ∧
      ∀ (σ : Gal(Ω/F)) (τ : Gal(L/F)), (∀ a : L,
        σ (algebraMap L Ω a) = algebraMap L Ω (τ a)) →
          ∀ x, algebraMap L Ω ∘ U τ x = T σ (algebraMap L Ω ∘ x) := by
  let e := algebraMap L Ω
  have E (τ : Gal(L/F)) (x : ι → L) : ∃ y : ι → L, e ∘ y = T (τ.liftNormal Ω) (e ∘ x) :=
    h.over_fixed hidL (τ.liftNormal_commutes Ω) x
  choose U hU using E
  have hu (σ : Gal(Ω/F)) (τ : Gal(L/F)) (he : ∀ a : L, σ (e a) = e (τ a)) (x : ι → L) :
      e ∘ U τ x = T σ (e ∘ x) :=
    (hU τ x).trans (h.equal_lifts hidL
      (fun a => (τ.liftNormal_commutes Ω a).trans (he a).symm) x)
  have hi : Function.Injective (fun y : ι → L => e ∘ y) :=
    fun x y h => funext (fun i => e.injective (congrFun h i))
  refine ⟨U,⟨?_,?_,?_,?_⟩,hu⟩
  · intro x
    exact hi ((hu 1 1 (fun _ => rfl) x).trans (h.id _))
  · intro σ τ x
    apply hi
    have H (a : L) : (σ.liftNormal Ω * τ.liftNormal Ω) (e a) = e ((σ*τ) a) := by
      rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply]
      exact (congrArg (σ.liftNormal Ω) (τ.liftNormal_commutes Ω a)).trans
        (σ.liftNormal_commutes Ω (τ a))
    change e ∘ _ = e ∘ _
    rw [hu _ _ H,h.comp,hU,hU]
  · intro σ x y
    apply hi
    have he (v w : ι → L) : e ∘ (v + w) = e ∘ v + e ∘ w := funext fun _ => map_add e _ _
    change e ∘ _ = e ∘ _
    rw [hU,he,he,hU,hU,h.add]
  intro σ a x
  apply hi
  have he (t : L) (v : ι → L) : e ∘ (t • v) = e t • (e ∘ v) := funext fun _ => map_mul e _ _
  change e ∘ _ = e ∘ _
  rw [hU,he,he,hU,h.smul,show σ.liftNormal Ω (e a) = e (σ a) from σ.liftNormal_commutes Ω a]

end Semilinear

end
end ConjectureE.Gabber.Param.Veronese
