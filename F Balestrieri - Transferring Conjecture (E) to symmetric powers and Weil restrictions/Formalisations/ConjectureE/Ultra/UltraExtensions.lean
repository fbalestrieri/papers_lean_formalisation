import ConjectureE.Ultra.UltraGalois

/-! # Cyclic extensions of every degree of a residue ultraproduct -/

open Filter Module
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {ι J : Type} (U : Ultrafilter ι) (F E : ι → Type)
    [∀ i, Field (F i)] [∀ i, Field (E i)] [∀ i, Algebra (F i) (E i)]
    [Algebra (Product U F) (Product U E)]
    (alg : algebraMap (Product U F) (Product U E) = map U (fun i => algebraMap (F i) (E i)))
    [Fintype J]

include alg in
theorem sum_smul (v : J → ∀ i, E i) (g : J → ∀ i, F i) :
    ∑ j, (mk U F (g j)) • (mk U E (v j)) =
      mk U E (fun i => ∑ j, (g j i) • (v j i)) := by
  simp_rw [Algebra.smul_def,alg,map_mk,← map_mul]
  rw [← map_sum]
  exact congrArg (mk U E) (funext fun i => by rw [Finset.sum_apply]; rfl)

include alg in
theorem product_basis (b : ∀ i, Basis J (F i) (E i)) :
    Nonempty (Basis J (Product U F) (Product U E)) := by
  let v (j : J) (i : ι) := b i j
  let w (j : J) := mk U E (v j)
  have hl : LinearIndependent (Product U F) w := by
    apply Fintype.linearIndependent_iff.mpr
    intro g
    choose t ht using fun j => onto U F (g j)
    rw [show g = fun j => mk U F (t j) from (funext ht).symm]
    intro h j
    rw [show w = fun j => mk U E (v j) from rfl,sum_smul U F E alg,zero_iff] at h
    apply (zero_iff U F).mpr
    filter_upwards [h] with i hi
    exact Fintype.linearIndependent_iff.mp (b i).linearIndependent (fun j => t j i) hi j
  refine ⟨Basis.mk hl ?_⟩
  intro z _
  obtain ⟨x,rfl⟩ := onto U E z
  let g (j : J) (i : ι) := (b i).repr (x i) j
  have he : ∑ j, mk U F (g j) • w j = mk U E x := by
    rw [show w = fun j => mk U E (v j) from rfl,sum_smul U F E alg]
    exact congrArg (mk U E) (funext fun i => (b i).sum_repr (x i))
  rw [← he]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self j)))

theorem galois_of_frobenius {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : L →ₐ[K] L)
    (fixed : ∀ x, σ x = x → x ∈ (algebraMap K L).range) : IsGalois K L := by
  let τ := (Algebra.IsAlgebraic.algEquivEquivAlgHom K L).symm σ
  apply IsGalois.of_fixedField_eq_bot
  refine eq_bot_iff.mpr fun x hx => IntermediateField.mem_bot.mpr ?_
  exact fixed x ((IntermediateField.mem_fixedField_iff _ _).mp hx τ (Subgroup.mem_top τ))

/-- Over the residue ultraproduct one can specify the exact degree of a
finite Galois extension. -/
theorem specified_degree (G : ι → Type) [∀ i, Field (G i)] [∀ i, Finite (G i)]
    {m : ℕ} (hm : m ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra (Product U G) L)
      (_ : FiniteDimensional (Product U G) L) (_ : IsGalois (Product U G) L),
      finrank (Product U G) L = m := by
  choose D field finite ext hd using fun i => finite_extension (G i) hm
  let K := Product U G
  let L := Product U D
  let j := map U (fun i => algebraMap (G i) (D i))
  letI : Algebra K L := j.toAlgebra
  obtain ⟨b⟩ := product_basis U G D rfl (fun i => finBasisOfFinrankEq (G i) (D i) (hd i))
  haveI : FiniteDimensional K L := Module.Finite.of_basis b
  obtain ⟨σ,hσ⟩ := product_frobenius U G D rfl
  exact ⟨L,inferInstance,inferInstance,inferInstance,galois_of_frobenius σ hσ,
    (finrank_eq_card_basis b).trans (Fintype.card_fin m)⟩

end
end ConjectureE.Ultra
