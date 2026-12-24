import ConjectureE.Gabber.ParameterRelations

/-! # Generic parameter relations with coefficients in a finitely generated algebra -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι J : Type}

/-- A bound on the number of algebra generators. -/
def Generated (k R : Type) [Field k] [CommRing R] [Algebra k R] (d : ℕ) : Prop :=
  ∃ g : Finset R, g.card ≤ d ∧ Algebra.adjoin k (g : Set R) = ⊤

variable [Algebra k R] {d : ℕ}

theorem Generated.image (h : Generated k R d) (f : R →ₐ[k] K) :
    ∃ s : Finset K, s.card ≤ d ∧ ∀ z, f z ∈ IntermediateField.adjoin k (s : Set K) := by
  classical
  obtain ⟨g,hg,he⟩ := h
  let s := g.image f
  let F := IntermediateField.adjoin k (s : Set K)
  have hc : Algebra.adjoin k (g : Set R) ≤ F.toSubalgebra.comap f := by
    refine Algebra.adjoin_le fun z hz => ?_
    exact IntermediateField.subset_adjoin k (s : Set K) (Finset.mem_image_of_mem f hz)
  rw [he] at hc
  exact ⟨s,Finset.card_image_le.trans hg,fun z => hc (show z ∈ (⊤ : Subalgebra k R) from trivial)⟩

variable [Fintype ι]

theorem Generated.rank_bound (h : Generated k R d) (f : R →ₐ[k] K)
    {x : ι → K} (hx : AlgebraicIndependent k x) (A : J → ι → R)
    (hz : ∀ j, ∑ i, f (A j i) * x i = 0) :
    finrank K (Submodule.span K (Set.range fun j => f ∘ A j)) ≤ d := by
  classical
  obtain ⟨s,hs,hf⟩ := h.image f
  let F := IntermediateField.adjoin k (s : Set K)
  let L : (ι → F) →ₗ[F] K :=
    { toFun := fun u => ∑ i, (u i : K) * x i
      map_add' := by intro a b; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a b; simp [Algebra.smul_def,Finset.mul_sum,mul_assoc] }
  have hr : Set.range x ⊆ Set.range L := by
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i (1 : F),?_⟩
    change ∑ j, (((Pi.single i (1 : F) : ι → F) j : F) : K) * x j = x i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  let b := finBasis F (LinearMap.ker L)
  let v := fun i j => ((b i).val j : K)
  have he : Submodule.span K (Set.range fun j => f ∘ A j) ≤ Submodule.span K (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    let u : LinearMap.ker L := ⟨fun i => ⟨f (A j i),hf _⟩,hz j⟩
    have hu : f ∘ A j = ∑ i, ((b.repr u i : F) : K) • v i := by
      funext a
      have e := congrArg (fun w : LinearMap.ker L => (w.val a : K)) (b.sum_repr u).symm
      simpa [-Module.Basis.sum_repr,Submodule.coe_sum,Finset.sum_apply,v,u] using e
    dsimp only
    rw [hu]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  exact (Submodule.finrank_mono he).trans ((finrank_range_le_card (R := K) v).trans
    ((Fintype.card_fin _).le.trans ((relation_bound hx s L hr).trans hs)))

end
end ConjectureE.Gabber
