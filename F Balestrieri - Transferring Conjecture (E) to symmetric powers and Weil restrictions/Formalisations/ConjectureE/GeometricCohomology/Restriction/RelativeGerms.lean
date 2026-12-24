import ConjectureE.GeometricCohomology.Restriction.IntegralDuality

/-! # Germs of singular cochains along subspaces -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Weak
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

open Support
variable {P Q R : Set X}

def ZeroOn (x : SC X K n) (U : Set X) : Prop := ∀ z ∈ U, z ∉ supp x

def RelativeOn (x : SC X K n) (U T : Set X) : Prop :=
  ZeroOn (cut (Support.sub T) K n x) ((Support.sub T) ⁻¹' U)

theorem ZeroOn.mono {x : SC X K n} (h : ZeroOn x A) (i : B ⊆ A) : ZeroOn x B :=
  fun z hz => h z (i hz)

theorem ZeroOn.add {x y : SC X K n} (h : ZeroOn x A) (g : ZeroOn y A) : ZeroOn (x+y) A :=
  fun z hz e => (supp_add _ _ e).elim (h z hz) (g z hz)

theorem ZeroOn.sub {x y : SC X K n} (h : ZeroOn x A) (g : ZeroOn y A) : ZeroOn (x-y) A :=
  fun z hz e => (supp_sub _ _ e).elim (h z hz) (g z hz)

theorem ZeroOn.deriv {x : SC X K n} (h : ZeroOn x A) : ZeroOn (deriv x) A :=
  fun z hz e => h z hz (supp_deriv _ e)

theorem ZeroOn.d {x : SC X K n} (h : ZeroOn x A) (m : ℕ) :
    ZeroOn (Node.Cohomology.d (chains X) K n m x) A :=
  fun z hz e => h z hz (supp_d _ _ e)

theorem ZeroOn.zero : ZeroOn (0 : SC X K n) A :=
  by intro z _ h; rw [supp_zero] at h; exact h

theorem ZeroOn.union {x : SC X K n} (ha : ZeroOn x A) (hb : ZeroOn x B) :
    ZeroOn x (A ∪ B) := fun z hz => hz.elim (ha z) (hb z)

theorem vanishes_cut (f : Y ⟶ X) {x : SC X K n} (h : Vanishes x A) :
    Vanishes (cut f K n x) (f ⁻¹' A) := by
  apply (vanishes_iff _ _).mpr
  intro σ hσ
  exact (cut_apply _ _ _).trans ((vanishes_iff _ _).mp h _ hσ)

theorem ZeroOn.cut {x : SC X K n} (h : ZeroOn x A) (f : Y ⟶ X) :
    ZeroOn (cut f K n x) (f ⁻¹' A) := by
  intro y hy
  obtain ⟨U,hU,hu,hx⟩ := outside.mp (h _ hy)
  exact outside.mpr ⟨_,hU.preimage f.hom.continuous,hu,vanishes_cut f hx⟩

theorem ZeroOn.relative {x : SC X K n} (h : ZeroOn x A) (P : Set X) : RelativeOn x A P :=
  h.cut (Support.sub P)

theorem RelativeOn.mono {x : SC X K n} (h : RelativeOn x A P) (i : B ⊆ A) : RelativeOn x B P :=
  ZeroOn.mono h (Set.preimage_mono i)

theorem RelativeOn.add {x y : SC X K n} (h : RelativeOn x A P) (g : RelativeOn y A P) :
    RelativeOn (x+y) A P := by unfold RelativeOn; rw [map_add]; exact ZeroOn.add h g

theorem RelativeOn.sub {x y : SC X K n} (h : RelativeOn x A P) (g : RelativeOn y A P) :
    RelativeOn (x-y) A P := by unfold RelativeOn; rw [map_sub]; exact ZeroOn.sub h g

theorem RelativeOn.d {x : SC X K n} (h : RelativeOn x A P) (m : ℕ) :
    RelativeOn (Node.Cohomology.d (chains X) K n m x) A P := by
  unfold RelativeOn
  rw [cut_d]
  exact ZeroOn.d h _

theorem RelativeOn.union {x : SC X K n} (ha : RelativeOn x A P) (hb : RelativeOn x B P) :
    RelativeOn x (A ∪ B) P := ZeroOn.union ha hb

theorem RelativeOn.zero : RelativeOn (0 : SC X K n) A P := ZeroOn.zero.relative _

theorem vanishes_image {f : Y ⟶ X} (hf : Topology.IsEmbedding f)
    {x : SC X K n} {U : Set Y} (h : Vanishes (cut f K n x) U) : Vanishes x (f '' U) := by
  let i := Support.sub U ≫ f
  have he : Topology.IsEmbedding i := hf.comp (emb _)
  have hr : Set.range i = f '' U := by
    change Set.range (f ∘ Support.sub U) = _
    rw [Set.range_comp,range_sub]
  rw [vanishes_iff,← hr,← cut_zero_iff he]
  exact (cut_comp _ _ _).trans h

theorem zero_image {f : Y ⟶ X} (hf : Topology.IsOpenEmbedding f)
    {x : SC X K n} {U : Set Y} (h : ZeroOn (cut f K n x) U) : ZeroOn x (f '' U) := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨V,hV,hv,hx⟩ := outside.mp (h z hz)
  exact outside.mpr ⟨_,hf.isOpenMap V hV,⟨z,hv,rfl⟩,vanishes_image hf.isEmbedding hx⟩

theorem zero_range {f : Y ⟶ X} (hf : Topology.IsOpenEmbedding f)
    {x : SC X K n} (h : ZeroOn (cut f K n x) Set.univ) : ZeroOn x (Set.range f) := by
  simpa only [Set.image_univ] using zero_image hf h

theorem RelativeOn.open_iff (hp : IsOpen P) {x : SC X K n} :
    RelativeOn x A P ↔ ZeroOn x (A ∩ P) := by
  constructor
  · intro h
    rintro z ⟨hz,hp'⟩
    exact zero_image (sub_open hp) (x := x) (U := Support.sub P ⁻¹' A) h z
      ⟨⟨z,hp'⟩,hz,rfl⟩
  intro h
  exact (h.cut (Support.sub P)).mono (fun z hz => ⟨hz,z.property⟩)

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
