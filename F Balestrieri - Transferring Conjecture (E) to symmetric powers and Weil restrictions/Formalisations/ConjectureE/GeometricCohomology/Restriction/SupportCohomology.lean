import ConjectureE.GeometricCohomology.Restriction.Support

/-! # Supported cochains and relative cohomology -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Support
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

open Node.Excision Node.Subdivision
open scoped Simplicial
variable {E : Type} [TopologicalSpace E] {S T U V W : Set E}

variable {A B D : Set X}

/-- Replace vanishing at all germs on an open set by vanishing on
every simplex in that open set. The correction has zero germ there too. -/
theorem clear_open (hA : IsOpen A) {x : SC X K (n+1)} (hs : supp x ⊆ Aᶜ)
    (hx : Vanishes (deriv x) A) :
    ∃ y : SC X K n, supp y ⊆ Aᶜ ∧ Vanishes (x - deriv y) A := by
  let 𝒰 : Set (Set (space A)) :=
    {D | ∃ (B : Set X) (i : B ⊆ A), IsOpen B ∧ Vanishes x B ∧ D = Set.range (incl i)}
  have h𝒰 : Covers 𝒰 := by
    constructor
    · rintro _ ⟨B,i,hB,_,rfl⟩
      exact (incl_open i hB).isOpen_range
    intro z
    obtain ⟨V,hV,hv,h⟩ := outside.mp (fun he => hs he z.property)
    let i : V ∩ A ⊆ A := Set.inter_subset_right
    exact ⟨_,⟨_,i,hV.inter hA,h.mono Set.inter_subset_left,rfl⟩,
      (incl_mem i z).mpr ⟨hv,z.property⟩⟩
  have he : Negligible 𝒰 (cut (sub A) K (n+1) x) := by
    rintro σ ⟨_,⟨B,i,_,hb,rfl⟩,hσ⟩
    exact (cut_zero_iff (incl_emb i) _).mp ((cut_sub i x).trans hb) σ hσ
  obtain ⟨v,hv,hd⟩ := he.exact h𝒰 ((cut_deriv _ _).symm.trans hx)
  obtain ⟨y,hy⟩ := extend_singular (emb A).injective K n v
  change cut (sub A) K n y = v at hy
  refine ⟨y,?_,?_⟩
  · intro z hz h
    obtain ⟨_,⟨B,i,hB,hb',rfl⟩,hb⟩ := h𝒰.2 ⟨z,h⟩
    refine hz ⟨B,hB,(incl_mem i _).mp hb,?_⟩
    unfold Vanishes
    rw [← cut_sub i,hy]
    exact (cut_zero_iff (incl_emb i) _).mpr fun σ hσ =>
      hv σ ⟨_,⟨_,i,hB,hb',rfl⟩,hσ⟩
  unfold Vanishes
  rw [map_sub,cut_deriv,hy,hd,sub_self]

theorem clear_closed (hA : IsClosed A) {x : SC X K (n+1)} (hs : supp x ⊆ A)
    (hx : Vanishes (deriv x) Aᶜ) :
    ∃ y : SC X K n, supp y ⊆ A ∧ Vanishes (x - deriv y) Aᶜ := by
  simpa only [compl_compl] using
    clear_open hA.isOpen_compl (by simpa only [compl_compl] using hs) hx

theorem supp_d (x : SC X K n) (m : ℕ) :
    supp (Node.Cohomology.d (chains X) K n m x) ⊆ supp x := by
  intro z hz
  by_contra e
  obtain ⟨U,hU,hu,h⟩ := outside.mp e
  refine hz ⟨U,hU,hu,?_⟩
  unfold Vanishes at *
  rw [cut_d,h,map_zero]

def forms (A : Set X) (K : Type) [CommRing K] (n : ℕ) : Submodule K (SC X K n) where
  carrier := {x | supp x ⊆ A}
  zero_mem' := by change supp (0 : SC X K n) ⊆ A; rw [supp_zero]; exact Set.empty_subset _
  add_mem' hx hy := (supp_add _ _).trans (Set.union_subset hx hy)
  smul_mem' t x hx := (supp_smul t x).trans hx

abbrev closedForms (A : Set X) (K : Type) [CommRing K] (n : ℕ) :=
  cocycles (chains X) K n ⊓ forms A K n

def intoClosed (A : Set X) (K : Type) [CommRing K] (n : ℕ) :
    forms A K (n-1) →ₗ[K] closedForms A K n :=
  ((Node.Cohomology.d (chains X) K (n-1) n).domRestrict _).codRestrict _ (fun x =>
    ⟨Node.Cohomology.d_d x.val _ _,(supp_d x.val _).trans x.property⟩)

abbrev exactForms (A : Set X) (K : Type) [CommRing K] (n : ℕ) :=
  LinearMap.range (intoClosed A K n)

/-- On a compact ambient space, the cohomology with supports contained
in the open set A models compactly supported cohomology there. -/
abbrev Hc (A : Set X) (K : Type) [CommRing K] (n : ℕ) :=
  closedForms A K n ⧸ exactForms A K n

abbrev hc (x : closedForms A K n) : Hc A K n := (exactForms A K n).mkQ x

theorem hc_zero (x : closedForms A K (n+1)) :
    hc x = 0 ↔ ∃ y : SC X K n, supp y ⊆ A ∧ deriv y = x.val := by
  rw [hc,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨y,h⟩ => ⟨y.val,y.property,congrArg Subtype.val h⟩,
    fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,Subtype.ext h⟩⟩

theorem forms_mono (i : A ⊆ B) : forms A K n ≤ forms B K n :=
  fun _ h => Set.Subset.trans h i

theorem closedForms_mono (i : A ⊆ B) : closedForms A K n ≤ closedForms B K n :=
  inf_le_inf_left _ (forms_mono i)

def extend (i : A ⊆ B) (K : Type) [CommRing K] (n : ℕ) : Hc A K n →ₗ[K] Hc B K n :=
  (exactForms A K n).mapQ (exactForms B K n) (Submodule.inclusion (closedForms_mono i))
    (by
      rintro _ ⟨y,rfl⟩
      exact ⟨Submodule.inclusion (forms_mono i) y,rfl⟩)

theorem extend_comp (i : A ⊆ B) (j : B ⊆ D) (x : Hc A K n) :
    extend j K n (extend i K n x) = extend (i.trans j) K n x := by
  obtain ⟨u,rfl⟩ := (exactForms A K n).mkQ_surjective x
  rfl

end
end ConjectureE.GeometricCohomology.Lefschetz.Support
