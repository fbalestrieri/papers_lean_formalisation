import ConjectureE.GeometricCohomology.Restriction.PuncturedThree

/-! # The local cohomology of real four-space -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Support
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [Field K] [Field L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

abbrev Model := ℝ × Sphere.E
abbrev ambient := TopCat.of Model

namespace Four
open scoped unitInterval

def tube : Set Model := {z | z.2 ≠ 0}

def half (e : ℝ) : Set Model := {z | z.2 ≠ 0 ∨ 0 < e * z.1}

theorem half_open (e : ℝ) : IsOpen (half e) :=
  (isOpen_ne_fun continuous_snd continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))

theorem halves : Cover ({(0 : Model)}ᶜ) (half 1) (half (-1)) tube where
  left := half_open _
  right := half_open _
  union z := by
    change z ≠ 0 ↔ (z.2 ≠ 0 ∨ 0 < 1 * z.1) ∨ (z.2 ≠ 0 ∨ 0 < -1 * z.1)
    rw [one_mul,neg_one_mul]
    constructor
    · intro hz
      by_contra! h
      exact hz (Prod.ext (by change z.1 = 0; linarith) h.1.1)
    · rintro h rfl
      simp at h
  inter z := by
    change z.2 ≠ 0 ↔ (z.2 ≠ 0 ∨ 0 < 1 * z.1) ∧ (z.2 ≠ 0 ∨ 0 < -1 * z.1)
    rw [one_mul,neg_one_mul]
    exact ⟨fun h => ⟨.inl h,.inl h⟩,by
      rintro ⟨h|h,k|k⟩ <;> first | assumption | linarith⟩

theorem contractible {e : ℝ} (he : e ≠ 0) : ContractibleSpace (half e) := by
  let c : Model := (e,0)
  have hc : c ∈ half e := .inr (mul_self_pos.mpr he)
  apply StarConvex.contractibleSpace (x := c) _ ⟨_,hc⟩
  intro v hv a b ha hb hab
  rcases hb.eq_or_lt with h|h
  · subst b
    rw [add_zero] at hab
    simpa [hab] using hc
  rcases hv with hv|hv
  · left
    change a • (0 : Sphere.E) + b • v.2 ≠ 0
    rw [smul_zero,zero_add]
    exact smul_ne_zero h.ne' hv
  · right
    change 0 < e * (a * e + b * v.1)
    rw [mul_add,mul_left_comm e a,mul_left_comm e b]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha (mul_self_nonneg _)) (mul_pos h hv)

def insert : space Sphere.punctured ⟶ space tube :=
  TopCat.ofHom ⟨fun z => ⟨(0,z.val),(Sphere.punctured_iff _).mp z.property⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

def project : space tube ⟶ space Sphere.punctured :=
  TopCat.ofHom ⟨fun z => ⟨z.val.2,(Sphere.punctured_iff _).mpr z.property⟩,
    (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩

def straight : TopCat.Homotopy (project ≫ insert) (𝟙 (space tube)) where
  toContinuousMap :=
    ⟨fun p => ⟨(p.1.val * p.2.val.1,p.2.val.2),p.2.property⟩,
      by fun_prop⟩
  map_zero_left z := by
    apply Subtype.ext
    change ((0 : ℝ) * z.val.1,z.val.2) = (0,z.val.2)
    rw [zero_mul]
  map_one_left z := by
    apply Subtype.ext
    change ((1 : ℝ) * z.val.1,z.val.2) = z.val
    rw [one_mul]

def punctured (K : Type) [Field K] (n : ℕ) :
    Singular (space ({(0 : Model)}ᶜ)) K (n+2) ≃ₗ[K] Singular (space Sphere.punctured) K (n+1) := by
  haveI := contractible (one_ne_zero : (1 : ℝ) ≠ 0)
  haveI := contractible (by norm_num : (-1 : ℝ) ≠ 0)
  exact (suspension halves K n).symm.trans (LinearEquiv.ofBijective _
    (restrict_bijective insert project (ContinuousMap.Homotopy.refl _) straight K _))

def point_iso (K : Type) [Field K] (n : ℕ) :
    Local ({(0 : Model)} : Set ambient) K (n+3) ≃ₗ[K] Singular (space Sphere.punctured) K (n+1) :=
  (LinearEquiv.ofBijective _ (connect_bijective (emb _).injective K (n+1))).symm.trans
    (punctured K n)

theorem low (K : Type) [Field K] : Subsingleton (Local ({(0 : Model)} : Set ambient) K 3) := by
  haveI := punctured_low K
  exact (point_iso K 0).injective.subsingleton

theorem middle (K : Type) [Field K] :
    Nonempty (Local ({(0 : Model)} : Set ambient) K 4 ≃ₗ[K] K) := by
  obtain ⟨e⟩ := punctured_middle K
  exact ⟨(point_iso K 1).trans e⟩

theorem high (K : Type) [Field K] (n : ℕ) :
    Subsingleton (Local ({(0 : Model)} : Set ambient) K (n+5)) := by
  haveI := punctured_high K n
  exact (point_iso K (n+2)).injective.subsingleton

end Four
end
end ConjectureE.GeometricCohomology.Lefschetz.Support
