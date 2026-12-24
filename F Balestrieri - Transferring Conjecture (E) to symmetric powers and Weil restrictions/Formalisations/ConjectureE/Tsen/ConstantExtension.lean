import ConjectureE.Tsen.FiniteAgreement

/-! # Restriction and splitting over a compositum -/

open IntermediateField
open scoped Polynomial nonZeroDivisors
namespace ConjectureE.Tsen
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (C L : IntermediateField F Ω)

abbrev composite := adjoin C (L : Set Ω)
abbrev embed : L →ₐ[F] composite C L :=
  inclusion (F := (composite C L).restrictScalars F) (fun _ hx => subset_adjoin C _ hx)

variable [IsGalois F Ω] [FiniteDimensional F L] [IsGalois F L]

omit [IsGalois F L] in
theorem composite_finite : FiniteDimensional C (composite C L) := by
  obtain ⟨s,hs,eq⟩ := finite_generators L
  have he : composite C L = adjoin C s := by
    apply restrictScalars_injective F
    rw [composite,restrictScalars_adjoin,restrictScalars_adjoin,adjoin_union,adjoin_union,
      eq,adjoin_self,adjoin_self]
  rw [he]
  haveI := hs.to_subtype
  exact finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)

omit [FiniteDimensional F L] in
theorem composite_galois : IsGalois C (composite C L) := by
  haveI : IsGalois C Ω := IsGalois.tower_top_of_isGalois F C Ω
  haveI : Normal C (composite C L) := by
    apply normal_iff_forall_map_le.mpr
    intro σ
    rw [composite,adjoin_map]
    apply adjoin.mono
    exact fun _ hx => normal_iff_forall_map_le.mp (inferInstance : Normal F L)
      (σ.restrictScalars F) hx
  exact { }

omit [IsGalois F Ω] [FiniteDimensional F L] in
theorem restriction :
    ∃ r : Gal((composite C L)/C) →* Gal(L/F), Function.Injective r ∧
      ∀ g x, embed C L (r g x) = g (embed C L x) := by
  let f := embed C L
  letI : Algebra L (composite C L) := f.toRingHom.toAlgebra
  haveI : IsScalarTower F L (composite C L) := IsScalarTower.of_algebraMap_eq'
    f.comp_algebraMap.symm
  let u : Gal((composite C L)/C) →* Gal((composite C L)/F) :=
    ⟨⟨fun g => g.restrictScalars F,rfl⟩,fun _ _ => rfl⟩
  let r := (AlgEquiv.restrictNormalHom L).comp u
  have he (g : Gal((composite C L)/C)) (x : L) : embed C L (r g x) = g (embed C L x) :=
    (u g).restrictNormal_commutes L x
  refine ⟨r,?_,he⟩
  intro g h e
  have hgh : g.toAlgHom = h.toAlgHom := by
    apply adjoin_algHom_ext C
    intro x hx
    exact (he g ⟨x,hx⟩).symm.trans ((congrArg (fun t : Gal(L/F) => embed C L (t ⟨x,hx⟩))
      e).trans (he h ⟨x,hx⟩))
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hgh x

variable {L} {c : Gal(L/F) → Gal(L/F) → Lˣ}

omit [FiniteDimensional F L] [IsGalois F Ω] [IsGalois F L] in
theorem cocycle_map {E M : Type} [Field E] [Field M] [Algebra E M]
    [Algebra F M] (j : L →ₐ[F] M)
    (r : Gal(M/E) →* Gal(L/F)) (he : ∀ g x, j (r g x) = g (j x)) (h : Cocycle c) :
    Cocycle (fun g t => Units.map j.toRingHom.toMonoidHom (c (r g) (r t))) := by
  intro g t s
  change g (j _) * j _ = j _ * j _
  rw [← he,map_mul r,map_mul r,← map_mul j,← map_mul j,h]

def SolvedAt (L : IntermediateField F Ω) [IsGalois F L] (c : Gal(L/F) → Gal(L/F) → Lˣ)
    (a : Gal(L/F) → Ωˣ) (σ τ : Gal(Ω/F)) :=
  let r : Gal(Ω/F) →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  σ (a (r τ) : Ω) * (a (r σ) : Ω) =
    ((c (r σ) (r τ) : L) : Ω) * (a (r σ * r τ) : Ω)

/-- Choose a cochain with values in the algebraic closure, indexed by
the original finite group. Its equation holds on the subgroup fixing C. -/
theorem ambient_solution (hc : COne C) (h : Cocycle c) :
    ∃ a : Gal(L/F) → Ωˣ, ∀ σ ∈ C.fixingSubgroup, ∀ τ ∈ C.fixingSubgroup,
      SolvedAt L c a σ τ := by
  haveI := composite_finite C L
  haveI := composite_galois C L
  obtain ⟨r,hi,he⟩ := restriction C L
  obtain ⟨b,hb⟩ := split_cocycle hc (cocycle_map (embed C L) r he h)
  let M := composite C L
  let a := Function.extend r (fun g => Units.map M.val.toRingHom.toMonoidHom (b g))
    (fun _ => 1)
  have ha (g : Gal(M/C)) : (a (r g) : Ω) = ((b g : M) : Ω) :=
    congrArg Units.val (hi.extend_apply _ _ g)
  have lift (σ : Gal(Ω/F)) (hσ : σ ∈ C.fixingSubgroup) :
      ∃ g : Gal(M/C), r g = AlgEquiv.restrictNormalHom L σ ∧
        ∀ x : M, ((g x : M) : Ω) = σ x := by
    let u : Gal(Ω/C) := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv)
      (fun x => (IntermediateField.mem_fixingSubgroup_iff C σ).mp hσ x x.property)
    let g := AlgEquiv.restrictNormalHom M u
    have hg (x : M) : ((g x : M) : Ω) = σ x := AlgEquiv.restrictNormalHom_apply M u x
    refine ⟨g,AlgEquiv.ext fun x => Subtype.ext ?_,hg⟩
    exact (congrArg (fun y : M => y.val) (he g x)).trans
      ((hg (embed C L x)).trans (AlgEquiv.restrictNormalHom_apply L σ x).symm)
  refine ⟨a,fun σ hσ τ hτ => ?_⟩
  obtain ⟨g,hg,eg⟩ := lift σ hσ
  obtain ⟨t,ht,_⟩ := lift τ hτ
  dsimp only [SolvedAt]
  rw [← hg,← ht,← map_mul,ha,ha,ha,← eg]
  exact congrArg (fun x : M => x.val) (hb g t)

/-- The cocycle becomes split after adjoining just finitely many
constants. No finiteness assumption is made on the full constant field. -/
theorem finite_solution (k : Type) [Field k] {D : Type} [Field D] [Algebra k D]
    [IsGalois k D] (ι : D →+* Ω) (hc : COne (adjoin F (Set.range ι))) (h : Cocycle c) :
    ∃ (K : FiniteGaloisIntermediateField k D) (a : Gal(L/F) → Ωˣ),
      ∀ σ τ : Gal(Ω/F), (∀ x : K, σ (ι x) = ι x) → (∀ x : K, τ (ι x) = ι x) →
        SolvedAt L c a σ τ := by
  obtain ⟨a,ha⟩ := ambient_solution _ hc h
  let s := Set.range (fun g => (a g : Ω))
  let M := FiniteGaloisIntermediateField.adjoin F s
  let N := L ⊔ M.toIntermediateField
  have hn (g) : (a g : Ω) ∈ N :=
    (show M.toIntermediateField ≤ N from le_sup_right)
      (FiniteGaloisIntermediateField.subset_adjoin F s ⟨g,rfl⟩)
  obtain ⟨K,hK⟩ := finite_constants k ι N
  refine ⟨K,a,fun σ τ hσ hτ => ?_⟩
  obtain ⟨g,hg,eg⟩ := hK σ hσ
  obtain ⟨t,ht,et⟩ := hK τ hτ
  let r : Gal(Ω/F) →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  have eq {p q : Gal(Ω/F)} (e : ∀ x ∈ N, p x = q x) : r p = r q := by
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext ((AlgEquiv.restrictNormalHom_apply L p x).trans
      ((e _ ((show L ≤ N from le_sup_left) x.property)).trans
        (AlgEquiv.restrictNormalHom_apply L q x).symm))
  have he := ha g hg t ht
  dsimp only [SolvedAt] at he ⊢
  rw [show AlgEquiv.restrictNormalHom L g = _ from eq eg,
    show AlgEquiv.restrictNormalHom L t = _ from eq et,eg _ (hn _)] at he
  exact he

end
end ConjectureE.Tsen
