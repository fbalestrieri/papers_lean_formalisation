import ConjectureE.Hypersurface.CutDifferential

/-! # Tangent vectors annihilating the equations of a complete intersection -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Hypersurface SmoothDimension TrivSqZeroExt

variable {R A E : Type} [CommRing R] [CommRing A] [Field E] {m n r : ℕ}

/-- Select free coordinates for the common kernel of at most `r`
linear equations. Their coordinate vectors are dual to the selected
ambient coordinates. -/
theorem free_coordinates (D : Fin r → Fin n → E) (h : m + r ≤ n) :
    ∃ (l : Fin m → Fin n) (L : Fin m → (Fin n → E) →ₗ[E] E),
      (∀ i j, L i (D j) = 0) ∧
        ∀ i j, L i (fun u => if u = l j then 1 else 0) = if i = j then 1 else 0 := by
  classical
  let v (i : Fin n) (j : Fin r) := D j i
  obtain ⟨κ,a,ha,hsp,hli⟩ := exists_linearIndependent' E v
  letI := Finite.of_injective a ha
  letI := Fintype.ofFinite κ
  have hc := (Fintype.card_range_le a).trans hli.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_fin] at hc
  obtain ⟨q⟩ : Nonempty (Fin m ↪ ↥(Set.range a)ᶜ) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_compl_set,Fintype.card_fin,Fintype.card_fin]
    omega
  let l := Subtype.val ∘ q
  have hl : Function.Injective l := Subtype.val_injective.comp q.injective
  have hn (u : κ) (j : Fin m) : a u ≠ l j := fun e => (q j).property ⟨u,e⟩
  have hm (i : Fin m) : v (l i) ∈ Submodule.span E (Set.range (v ∘ a)) := by
    rw [hsp]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun E).mp (hm i)
  let L (i : Fin m) : (Fin n → E) →ₗ[E] E :=
    LinearMap.proj (l i) - ∑ u, c i u • LinearMap.proj (a u)
  have he (i : Fin m) (x : Fin n → E) :
      L i x = x (l i) - ∑ u, c i u * x (a u) := by
    simp [L,LinearMap.sum_apply]
  refine ⟨l,L,?_,?_⟩
  · intro i j
    rw [he,sub_eq_zero]
    simpa [v,Finset.sum_apply] using (congrFun (hc i) j).symm
  · intro i j
    rw [he]
    simp only [hn,if_false,mul_zero,Finset.sum_const_zero,sub_zero,hl.eq_iff]

section
variable [Algebra R A] (e : A →+* E) (δ : Fin n → Derivation R A A)

def directionalJet (L : (Fin n → E) →ₗ[E] E) : A →+* Dual E where
  toFun x := (e x,L (fun i => e (δ i x)))
  map_zero' := by
    apply TrivSqZeroExt.ext
    · exact map_zero e
    change L (fun i => e (δ i 0)) = 0
    simp
    exact map_zero L
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact map_one e
    change L (fun i => e (δ i 1)) = 0
    simp
    exact map_zero L
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add e x y
    change L (fun i => e (δ i (x+y))) = L (fun i => e (δ i x)) + L (fun i => e (δ i y))
    rw [← map_add]
    congr 1
    ext i
    simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul e x y
    change L (fun i => e (δ i (x*y))) =
      e x * L (fun i => e (δ i y)) + L (fun i => e (δ i x)) * e y
    rw [mul_comm _ (e y),← smul_eq_mul (e x),← smul_eq_mul (e y),← map_smul,← map_smul,← map_add]
    congr 1
    ext i
    simp [Derivation.leibniz]

theorem directionalJet_base (L : (Fin n → E) →ₗ[E] E) :
    (directionalJet e δ L).comp (algebraMap R A) = (constJet E).comp (e.comp (algebraMap R A)) := by
  ext x
  · rfl
  · change L (fun i => e (δ i (algebraMap R A x))) = 0
    simp
    exact map_zero L

end

/-- If one of the equations has zero relative differential at the
point, the tangent space contains at least the indicated number of
independent directions, even after imposing all the other equations. -/
theorem excess_jets {c : R →+* A} (hc : c.IsStandardSmoothOfRelativeDimension n)
    (e : A →+* E) {f : A} {F : Fin r → A} (hf : e f = 0) (hF : ∀ i, e (F i) = 0)
    (hn : m + r ≤ n)
    (hδ : letI := c.toAlgebra; ∀ δ : Derivation R A A, e (δ f) = 0) :
    ∃ (t : Fin m → A) (j : Fin m → A →+* Dual E),
      (∀ i, (red E).comp (j i) = e) ∧
      (∀ i, (j i).comp c = (constJet E).comp (e.comp c)) ∧
      (∀ i, j i f = 0) ∧ (∀ i l, j i (F l) = 0) ∧
      ∀ i l, (j i (t l)).snd = if i = l then 1 else 0 := by
  letI := c.toAlgebra
  haveI := hc.toAlgebra
  haveI := e.domain_nontrivial
  obtain ⟨t,δ,h⟩ := coordinate_derivations R A n
  obtain ⟨l,L,hL,hl⟩ := free_coordinates (fun i a => e (δ a (F i))) hn
  refine ⟨t ∘ l,fun i => directionalJet e δ (L i),fun _ => RingHom.ext fun _ => rfl,
    fun _ => directionalJet_base ..,?_,?_,?_⟩
  · intro i
    apply TrivSqZeroExt.ext
    · exact hf
    change L i (fun a => e (δ a f)) = 0
    simp only [hδ]
    exact map_zero _
  · exact fun i b => TrivSqZeroExt.ext (hF b) (hL i b)
  · intro i b
    change L i (fun a => e (δ a (t (l b)))) = _
    simp only [h,apply_ite e,map_one,map_zero,hl]

end
end ConjectureE.GeometricCohomology
