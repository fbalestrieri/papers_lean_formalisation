import ConjectureE.Tsen.RationalConstants

/-! # A single finite Galois field supporting the splitting -/

open IntermediateField
open scoped Polynomial nonZeroDivisors
namespace ConjectureE.Tsen
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {k K F Ω : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    [Algebra k F] [Algebra k Ω] [IsScalarTower k F Ω]
    {L : IntermediateField F Ω} [FiniteDimensional F L] [IsGalois F L]

theorem support (j : K →ₐ[k] Ω) (s : Set Ω) (hs : s.Finite) (L : IntermediateField F Ω)
    [FiniteDimensional F L] [IsGalois F L] :
    ∃ M : FiniteGaloisIntermediateField F Ω, L ≤ M.toIntermediateField ∧
      (∀ x, j x ∈ M.toIntermediateField) ∧ s ⊆ M.toIntermediateField := by
  obtain ⟨t,ht,he⟩ := fg_def.mp (fg_top k K)
  let u := s ∪ (j '' t)
  haveI : Finite u := (hs.union (ht.image j)).to_subtype
  let N := FiniteGaloisIntermediateField.adjoin F u
  let M := (⟨L⟩ : FiniteGaloisIntermediateField F Ω) ⊔ N
  have hu : u ⊆ M.toIntermediateField :=
    (FiniteGaloisIntermediateField.subset_adjoin F u).trans
      (show N.toIntermediateField ≤ M.toIntermediateField from le_sup_right)
  refine ⟨M,le_sup_left,?_,Set.subset_union_left.trans hu⟩
  let D := (M.toIntermediateField.restrictScalars k).comap j
  have hd : ⊤ ≤ D := by
    rw [← he,adjoin_le_iff]
    exact fun x hx => hu (Or.inr ⟨x,hx,rfl⟩)
  exact fun x => hd (show x ∈ (⊤ : IntermediateField k K) from trivial)

omit [IsGalois F Ω] [FiniteDimensional F L] in
theorem restrict_sub {M : IntermediateField F Ω} (h : L ≤ M) :
    ∃ ρ : Gal(M/F) →* Gal(L/F), ∀ g x, inclusion h (ρ g x) = g (inclusion h x) := by
  letI : Algebra L M := (inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq'
    (inclusion h).comp_algebraMap.symm
  exact ⟨AlgEquiv.restrictNormalHom L,fun g x => g.restrictNormal_commutes L x⟩

theorem supported_solution {c : Gal(L/F) → Gal(L/F) → Lˣ}
    (j : K →ₐ[k] Ω) (a : Gal(L/F) → Ωˣ)
    (ha : ∀ σ τ : Gal(Ω/F), (∀ x, σ (j x) = j x) → (∀ x, τ (j x) = j x) →
      SolvedAt L c a σ τ) :
    ∃ (M : FiniteGaloisIntermediateField F Ω) (i : L →ₐ[F] M) (l : K →ₐ[k] M)
      (ρ : Gal(M/F) →* Gal(L/F)) (b : Gal(L/F) → Mˣ),
      (∀ g x, i (ρ g x) = g (i x)) ∧ ∀ g t : Gal(M/F),
        (∀ x, g (l x) = l x) → (∀ x, t (l x) = l x) →
        g (b (ρ t) : M) * (b (ρ g) : M) =
          i (c (ρ g) (ρ t) : L) * (b (ρ g * ρ t) : M) := by
  let s := Set.range (fun u => (a u : Ω))
  obtain ⟨M,hle,hk,hs⟩ := support j s (Set.finite_range _) L
  let i := inclusion hle
  let l : K →ₐ[k] M := j.codRestrict (M.toIntermediateField.restrictScalars k).toSubalgebra hk
  let b (g : Gal(L/F)) : Mˣ := Units.mk0 (⟨a g,hs ⟨g,rfl⟩⟩ : M)
    (fun e => (a g).ne_zero (congrArg Subtype.val e))
  obtain ⟨ρ,he⟩ := restrict_sub hle
  have eq (g : Gal(M/F)) : AlgEquiv.restrictNormalHom L (g.liftNormal Ω) = ρ g := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (AlgEquiv.restrictNormalHom_apply L _ x).trans
      ((g.liftNormal_commutes Ω (i x)).trans (congrArg (fun z : M => z.val) (he g x).symm))
  have fixes (g : Gal(M/F)) (h : ∀ x, g (l x) = l x) (x : K) :
      g.liftNormal Ω (j x) = j x :=
    (g.liftNormal_commutes Ω (l x)).trans (congrArg (fun z : M => z.val) (h x))
  refine ⟨M,i,l,ρ,b,he,fun g t hg ht => ?_⟩
  have e := ha _ _ (fixes g hg) (fixes t ht)
  dsimp only [SolvedAt] at e
  rw [eq,eq] at e
  apply Subtype.ext
  exact (congrArg (fun z : Ω => z * (a (ρ g) : Ω))
    (g.liftNormal_commutes Ω (b (ρ t))).symm).trans e

end
end ConjectureE.Tsen
