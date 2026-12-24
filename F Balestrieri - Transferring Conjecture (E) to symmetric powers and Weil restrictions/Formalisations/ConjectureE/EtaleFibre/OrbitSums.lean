import ConjectureE.EtaleFibre.AffineFundamental

/-! # Separating proper subgroups by orbit sums on a finite étale algebra -/

open CategoryTheory CategoryTheory.PreGaloisCategory
open scoped TensorProduct
namespace ConjectureE.EtaleFibre
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω]

/-- Dedekind independence distinguishes two different sums of geometric points. -/
theorem distinguish (C : Cover A) (S T : Finset (Points C Ω)) {x : Points C Ω}
    (xs : x ∈ S) (xt : x ∉ T) : ∃ a : C.B, ∑ y ∈ S, y a ≠ ∑ y ∈ T, y a := by
  classical
  by_contra! h
  letI : Fintype (Points C Ω) := Fintype.ofFinite _
  let f (s : Finset (Points C Ω)) (y : Points C Ω) : Ω := if y ∈ s then 1 else 0
  have E (U : Finset (Points C Ω)) :
      ∑ y, f U y • y.toLinearMap = ∑ y ∈ U, y.toLinearMap := by
    have e : Finset.univ.filter (fun y => y ∈ U) = U := by ext; simp
    rw [← e,Finset.sum_filter,e]
    simp [f,ite_smul]
  have z : ∑ y, (f S y - f T y) • y.toLinearMap = 0 := by
    rw [Finset.sum_congr rfl (fun y _ => sub_smul (f S y) (f T y) y.toLinearMap),Finset.sum_sub_distrib,E,E,sub_eq_zero]
    ext a
    simp only [LinearMap.sum_apply,AlgHom.toLinearMap_apply]
    exact h a
  have ne := linearIndependent_iff'.mp (linearIndependent_algHom_toLinearMap A C.B Ω)
    _ _ z x (Finset.mem_univ _)
  simp [f,xs,xt] at ne

/-- Sums on any finite set of points can be evaluated by a single
element of a finite étale algebra, compatibly with every path. -/
theorem represent_sum (C : Cover A) (S : Finset (Points C Ω)) (a : C.B) :
    ∃ (D : Cover A) (z : Points D Ω) (b : D.B), ∀ (E : Type) [Field E] [Algebra A E]
      (T : Path A Ω E), T.transport D z b = ∑ x ∈ S, T.transport C x a := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨unitCover A,Algebra.ofId A Ω,0,?_⟩
    intros
    simp
  | @insert x S hx ih =>
    obtain ⟨D,z,b,hb⟩ := ih
    obtain ⟨L,w,f,g,ef,eg⟩ := pair C D x z
    refine ⟨L,w,f a + g b,?_⟩
    intro E _ _ T
    rw [_root_.map_add,Finset.sum_insert hx,← hb E T]
    have h₁ := T.naturality C L f w
    have h₂ := T.naturality D L g w
    rw [ef] at h₁
    rw [eg] at h₂
    rw [h₁,h₂,AlgHom.comp_apply,AlgHom.comp_apply]

variable {G : Type} [Group G] (ρ : Fundamental A Ω →* G)

/-- A finite orbit sum fixed by the inverse image of a proper
subgroup but moved by the full group. -/
theorem moving_element (ho : IsOpen (ρ.ker : Set (Fundamental A Ω))) (H : Subgroup G)
    (hne : ¬ρ.range ≤ H) :
    ∃ (D : Cover A) (z : Points D Ω) (b : D.B),
      (∀ g, ρ g ∈ H → onFibre D g z b = z b) ∧ ∃ g, onFibre D g z b ≠ z b := by
  classical
  obtain ⟨C,x,hx⟩ := pointed_detection ho ρ.ker.one_mem
  let S := {y : Points C Ω | ∃ g, ρ g ∈ H ∧ onFibre C g x = y}
  let U := (Set.toFinite S).toFinset
  have u (y : Points C Ω) : y ∈ U ↔ ∃ g, ρ g ∈ H ∧ onFibre C g x = y :=
    Set.Finite.mem_toFinset _
  have xu : x ∈ U := (u _).mpr ⟨1,by rw [map_one]; exact H.one_mem,by simp⟩
  have ms (g) (hg : ρ g ∈ H) (y) (hy : y ∈ U) : onFibre C g y ∈ U := by
    obtain ⟨k,hk,rfl⟩ := (u _).mp hy
    exact (u _).mpr ⟨g*k,by rw [map_mul]; exact H.mul_mem hg hk,by rw [map_mul]; rfl⟩
  obtain ⟨k,hk⟩ : ∃ k, ρ k ∉ H := by
    by_contra! h
    exact hne (by rintro _ ⟨k,rfl⟩; exact h k)
  have out : onFibre C k x ∉ U := by
    intro h
    obtain ⟨g,hg,e⟩ := (u _).mp h
    have hgk : ρ (k⁻¹*g) = 1 := hx _ (by
      rw [map_mul,map_inv,Equiv.Perm.mul_apply,e]
      exact (onFibre C k).symm_apply_apply _)
    rw [map_mul,map_inv,inv_mul_eq_one] at hgk
    exact hk (hgk.symm ▸ hg)
  obtain ⟨a,ha⟩ := distinguish C (U.map (onFibre C k).toEmbedding) U
    (Finset.mem_map.mpr ⟨x,xu,rfl⟩) out
  obtain ⟨D,z,b,hb⟩ := represent_sum C U a
  have E (g : Fundamental A Ω) :
      onFibre D g z b = ∑ y ∈ U, onFibre C g y a := hb Ω (pathOfIso g)
  have e : z b = ∑ y ∈ U, y a := hb Ω (pathOfIso (Iso.refl _))
  refine ⟨D,z,b,fun g hg => ?_,k,?_⟩
  · rw [E,e]
    refine Finset.sum_equiv (onFibre C g) ?_ (fun _ _ => rfl)
    intro i
    refine ⟨ms g hg i,fun hi => ?_⟩
    simpa using ms g⁻¹ (by
      rw [map_inv]; exact H.inv_mem hg) _ hi
  rw [E,e]
  rwa [Finset.sum_map] at ha

end
end ConjectureE.EtaleFibre
