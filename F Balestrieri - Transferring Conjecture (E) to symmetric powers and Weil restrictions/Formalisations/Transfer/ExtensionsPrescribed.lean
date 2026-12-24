import Transfer.ExtensionsLocal

/-! # Prescribed local products at arbitrary places of number fields

This proves the arithmetic existence statement used in both Propositions
3.2 and 3.4. The factors need not be pairwise nonisomorphic.
-/

open NumberField
open scoped TensorProduct ConjectureE.LocalApproximation
namespace ConjectureE.Transfer
open LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {d : ℕ}

private theorem transport_open {K L : Type} [NormedField K] [NormedField L]
    (e : K ≃+* L) (h : ∀ x, ‖e x‖ = ‖x‖) {U : Set (Fin d → L)}
    (op : IsOpen U) : IsOpen {a : Fin d → K | (fun j => e (a j)) ∈ U} :=
  op.preimage (continuous_pi fun j =>
    (AddMonoidHomClass.isometry_of_norm e h).continuous.comp (continuous_apply j))

private theorem transfer_presentation {K : Type} [NormedField K]
    {A : Type} [CommRing A] [Algebra K A] (h : OpenPresentation d K A) :
    letI := (NormedField.toAbsoluteValue K).toNormedField
    OpenPresentation d K A := by
  obtain ⟨U,op,ne,h⟩ := h
  exact ⟨U,@transport_open d K K (NormedField.toAbsoluteValue K).toNormedField _
    (RingEquiv.refl _) (fun _ => rfl) U op,ne,h⟩

private abbrev nontrivial_extension (K L : Type) [NontriviallyNormedField K] [NormedField L]
    [NormedAlgebra K L] : NontriviallyNormedField L := by
  refine NontriviallyNormedField.mk ?_
  obtain ⟨a,ha⟩ := NontriviallyNormedField.non_trivial (α := K)
  exact ⟨algebraMap K L a,by rw [norm_algebraMap']; exact ha⟩

private theorem archimedean_presentation (K : Type) [NontriviallyNormedField K] [CompleteSpace K]
    [CharZero K] [NormedAlgebra K ℂ] {ι : Type} [Fintype ι] [Nonempty ι]
    (E : ι → Type) [∀ i, Field (E i)] [∀ i, Algebra K (E i)] [∀ i, Module.Finite K (E i)]
    (hd : Module.finrank K (∀ i, E i) = d) : OpenPresentation d K (∀ i, E i) := by
  let f (i) : E i →ₐ[K] ℂ := IsAlgClosed.lift
  letI : ∀ i, NormedField (E i) := fun i => NormedField.induced (E i) ℂ (f i) (f i).injective
  letI : ∀ i, NormedAlgebra K (E i) := fun i => by
    refine ⟨fun a x => ?_⟩
    change ‖f i (a • x)‖ ≤ ‖a‖ * ‖f i x‖
    rw [map_smul,norm_smul]
  letI : ∀ i, NontriviallyNormedField (E i) := fun i => nontrivial_extension K (E i)
  haveI : ∀ i, CompleteSpace (E i) := fun i => FiniteDimensional.complete K (E i)
  exact openPresentation_product E hd

variable {F : Type} [Field F] [NumberField F]

theorem local_presentation (v : Place F) {ι : Type} [Fintype ι] (E : ι → Type)
    [∀ i, Field (E i)] [∀ i, Algebra v.FieldAt (E i)] [∀ i, Module.Finite v.FieldAt (E i)]
    (hd : 0 < d) (he : Module.finrank v.FieldAt (∀ i, E i) = d) :
    OpenPresentation d v.FieldAt (∀ i, E i) := by
  haveI : Nonempty ι := by
    by_contra! h
    rw [Module.finrank_pi_fintype,Finset.sum_of_isEmpty] at he
    omega
  cases v with
  | finite u =>
    let K := FinitePlaces.Completion u
    letI := FinitePlaces.nontriviallyNormed u
    letI : ∀ i, NormedField (E i) := fun i => spectralNorm.normedField K (E i)
    letI : ∀ i, NormedAlgebra K (E i) := fun i => spectralNorm.normedAlgebra K (E i)
    letI : ∀ i, NontriviallyNormedField (E i) := fun i => nontrivial_extension K (E i)
    haveI : ∀ i, CompleteSpace (E i) := fun i => FiniteDimensional.complete K (E i)
    exact transfer_presentation (openPresentation_product (K := K) E he)
  | real u h => exact transfer_presentation (archimedean_presentation ℝ E he)
  | complex u h => exact transfer_presentation (archimedean_presentation ℂ E he)

/-- A number field, disjoint from a specified extension, with precisely
the required product of finite field extensions at each prescribed place. -/
theorem prescribed_local_products (M : Type) [Field M] [NumberField M] [Algebra F M]
    (S : Set (Place F)) (hS : S.Finite) (hd : 0 < d) (ι : S → Type) [∀ v, Fintype (ι v)]
    (E : ∀ v, ι v → Type) [∀ v i, Field (E v i)] [∀ v i, Algebra v.val.FieldAt (E v i)]
    [∀ v i, Module.Finite v.val.FieldAt (E v i)]
    (he : ∀ v : S, Module.finrank v.val.FieldAt (∀ i, E v i) = d) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L),
      Module.finrank F L = d ∧ IsField (M ⊗[F] L) ∧
        ∀ v : S, Nonempty (v.val.FieldAt ⊗[F] L ≃ₐ[v.val.FieldAt] (∀ i, E v i)) :=
  field_of_open_presentations M S hS hd _ fun v => local_presentation v.val (E v) hd (he v)

end
end ConjectureE.Transfer
