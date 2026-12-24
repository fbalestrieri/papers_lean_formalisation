import ConjectureE.BrauerGeometry.GaloisLinear

/-! # Descent and change of coordinates for spanning systems -/

open Module MvPolynomial
namespace ConjectureE.Gabber.Param.Veronese
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra F L] {m d n : ℕ}
    {ι : Type} {G : Fin (d+1) → MvPolynomial (Fin (m+1)) L}

/-- Spanning arbitrary degree n forms is stable under every linear
change of variables. -/
def Full (G : Fin (d+1) → MvPolynomial (Fin (m+1)) L) (n : ℕ) : Prop :=
  ∀ P : MvPolynomial (Fin (m+1)) L, P.IsHomogeneous n →
    P ∈ Submodule.span L (Set.range G)

theorem Full.substitute [Infinite L] (h : Full G n)
    {A B : Matrix (Fin (m+1)) (Fin (m+1)) L} (hB : B * A = 1)
    {c : L} (hc : c ≠ 0) : Full (fun i => c • linearSub A (G i)) n := by
  have E : ∀ t ∈ Submodule.span L (Set.range G),
      linearSub A t ∈ Submodule.span L (Set.range (fun i => c • linearSub A (G i))) := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i,rfl⟩ := ht
      have ha := Submodule.smul_mem
        (Submodule.span L (Set.range (fun i => c • linearSub A (G i)))) c⁻¹
        (Submodule.subset_span (Set.mem_range_self i))
      rwa [inv_smul_smul₀ hc] at ha
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | smul a t _ ht => rw [map_smul]; exact Submodule.smul_mem _ _ ht
  intro t ht
  have e := E _ (h _ (linear_homogeneous B ht))
  rwa [linear_inverse hB] at e

/-- Descend a linear combination coefficient by coefficient, using any
linear retraction of the field extension. -/
theorem descend_span {P : MvPolynomial ι F} {α : Type} {D : α → MvPolynomial ι F}
    (h : MvPolynomial.map (algebraMap F L) P ∈ Submodule.span L
      (Set.range (fun i => MvPolynomial.map (algebraMap F L) (D i)))) :
    P ∈ Submodule.span F (Set.range D) := by
  obtain ⟨π,hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F L)
    (LinearMap.ker_eq_bot.mpr (algebraMap F L).injective)
  have he (a : F) : π (algebraMap F L a) = a := DFunLike.congr_fun hπ a
  have E : ∀ t ∈ Submodule.span L
      (Set.range (fun i => MvPolynomial.map (algebraMap F L) (D i))),
      ∀ a : L, ∃ q ∈ Submodule.span F (Set.range D), ∀ s, coeff s q = π (a * coeff s t) := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i,rfl⟩ := ht
      intro a
      refine ⟨π a • D i,Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)),?_⟩
      intro s
      rw [coeff_smul,coeff_map,smul_eq_mul,mul_comm (π a),mul_comm a,
        ← Algebra.smul_def,map_smul,smul_eq_mul]
    | zero =>
      intro a
      exact ⟨0,Submodule.zero_mem _,fun s => by simp⟩
    | add f g _ _ hf hg =>
      intro a
      obtain ⟨p,hp,ep⟩ := hf a
      obtain ⟨q,hq,eq⟩ := hg a
      refine ⟨p+q,Submodule.add_mem _ hp hq,fun s => ?_⟩
      rw [coeff_add,coeff_add,ep,eq,mul_add,map_add]
    | smul a t _ ht =>
      intro b
      obtain ⟨q,hq,e⟩ := ht (b*a)
      exact ⟨q,hq,fun s => by rw [coeff_smul,smul_eq_mul,e,mul_assoc]⟩
  obtain ⟨q,hq,eq⟩ := E _ h 1
  have e : q = P := by
    ext s
    rw [eq,one_mul,coeff_map,he]
  exact e ▸ hq

theorem Family.descend_basis [Infinite L] (H : Family G n) (h : Full G n)
    (b : Basis (Fin (m+1)) L (Fin (m+1) → L)) {c : L} (hc : c ≠ 0)
    {D : Fin (d+1) → MvPolynomial (Fin (m+1)) F}
    (e : ∀ i, MvPolynomial.map (algebraMap F L) (D i) =
      c • linearSub ((Pi.basisFun L (Fin (m+1))).toMatrix b) (G i)) :
    Family D n ∧ Full D n := by
  let r := Pi.basisFun L (Fin (m+1))
  have hd : Full D n := by
    intro P hP
    apply descend_span (L := L)
    simp only [e]
    exact (h.substitute (A := r.toMatrix b) (B := b.toMatrix r)
      (by rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self]) hc) _ (hP.map _)
  refine ⟨family_of_full H.pos (fun i => ?_) hd,hd⟩
  apply IsHomogeneous.of_map (algebraMap F L).injective
  rw [e,smul_eq_C_mul]
  simpa only [zero_add] using
    (isHomogeneous_C _ c).mul (linear_homogeneous (r.toMatrix b) (H.hom i))

end
end ConjectureE.Gabber.Param.Veronese
