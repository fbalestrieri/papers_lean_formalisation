import ConjectureE.GeometricCohomology.Restriction.RelativeExact

/-! # Restriction of relative exactness to local charts -/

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

variable {f : Y ⟶ X}

def along (f : Y ⟶ X) (P : Set X) : space (f ⁻¹' P) ⟶ space P :=
  TopCat.ofHom ⟨fun z => ⟨f z.val,z.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem range_along (f : Y ⟶ X) (P : Set X) :
    Set.range (along f P) = Support.sub P ⁻¹' Set.range f := by
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  rintro ⟨y,hy⟩
  exact ⟨⟨y,show f y ∈ P from hy.symm ▸ z.property⟩,Subtype.ext hy⟩

theorem along_open (hf : Topology.IsOpenEmbedding f) (P : Set X) :
    Topology.IsOpenEmbedding (along f P) := by
  refine ⟨Topology.IsEmbedding.of_comp (along f P).hom.continuous (Support.sub P).hom.continuous
    (hf.isEmbedding.comp (emb (f ⁻¹' P))),?_⟩
  rw [range_along]
  exact hf.isOpen_range.preimage (Support.sub P).hom.continuous

theorem cut_along (f : Y ⟶ X) (P : Set X) (x : SC X K n) :
    cut (along f P) K n (cut (Support.sub P) K n x) =
      cut (Support.sub (f ⁻¹' P)) K n (cut f K n x) := by
  rw [← cut_comp,← cut_comp]
  rfl

theorem relative_range (hf : Topology.IsOpenEmbedding f) {x : SC X K n} :
    RelativeOn x (Set.range f) P ↔ RelativeOn (cut f K n x) Set.univ (f ⁻¹' P) := by
  unfold RelativeOn
  rw [← cut_along,← range_along,Set.preimage_univ]
  constructor
  · intro h
    exact (h.cut (along f P)).mono fun _ _ => Set.mem_range_self _
  exact zero_range (along_open hf P)

theorem exact_range (hf : Topology.IsOpenEmbedding f)
    (h : Subsingleton (Node.Excision.Rel (Support.sub (f ⁻¹' P)) K n))
    {x : SC X K n} (hd : ZeroOn (deriv x) (Set.range f)) (hp : RelativeOn x (Set.range f) P) :
    ExactOn x (Set.range f) P := by
  have he : ZeroOn (deriv (cut f K n x)) Set.univ := by
    rw [← cut_deriv]
    exact (hd.cut f).mono fun _ _ => Set.mem_range_self _
  obtain ⟨y,hy,hy'⟩ := relative_exact h he ((relative_range hf).mp hp)
  obtain ⟨z,hz⟩ := extend_singular hf.injective K (n-1) y
  change cut f K (n-1) z = y at hz
  refine ⟨z,(relative_range hf).mpr (by rw [hz]; exact hy),zero_range hf ?_⟩
  rw [map_sub,cut_d,hz]
  exact hy'

theorem relative_zero [PathConnectedSpace X] [Nonempty Y] (f : Y ⟶ X)
    (K : Type) [CommRing K] : Subsingleton (Node.Excision.Rel f K 0) := by
  have he (z : Node.Excision.Rel f K 0) : z = 0 := by
    obtain ⟨x,rfl⟩ := (rBoundaries _ _ _).mkQ_surjective z
    let u : cocycles (chains X) K 0 := ⟨x.val,x.property.1⟩
    let v : (Sing Y) _⦋0⦌ := ULift.up (constant (Domain 0) (Classical.arbitrary Y))
    have h : cut f K 0 x.val = 0 := x.property.2
    have hz : x = 0 := by
      refine Subtype.ext (simplex_ext (P := Sing X) ?_)
      intro σ
      exact (zero_constant u σ (image f v)).trans
        ((cut_apply f x.val v).symm.trans (DFunLike.congr_fun h _))
    rw [hz,map_zero]
  exact ⟨fun x y => (he x).trans (he y).symm⟩

theorem relative_low [ContractibleSpace X] [PathConnectedSpace Y]
    (hf : Function.Injective f) (hy : Subsingleton (Singular Y K 1)) (hn : n ≤ 2) :
    Subsingleton (Node.Excision.Rel f K n) := by
  interval_cases n
  · exact relative_zero _ _
  · haveI := contractible_zero X K 0
    exact one_pair hf
  haveI := contractible_zero X K 1
  exact (forgetRel_injective (n := 1) (extend_singular hf K 0)
    (fun z => ⟨0,Subsingleton.elim _ _⟩)).subsingleton

def GoodPair (P : Set Y) (K : Type) [CommRing K] : Prop :=
  PathConnectedSpace P ∧ Subsingleton (Singular (space P) K 1)

theorem uniform_chart [ContractibleSpace Y] (hf : Topology.IsOpenEmbedding f)
    {r s : ℝ} (hs : r < s) {L : ℝ → Set X} (h : ∀ t, r ≤ t → t < s → GoodPair (f ⁻¹' L t) K)
    (hn : n ≤ 2) (hi : Set.range f ⊆ D) :
    Uniform L r K n D (Set.range f) := by
  refine ⟨_,s,hf.isOpen_range,Set.Subset.rfl,hs,?_⟩
  intro t hr ht x hd hp
  obtain ⟨h₁,h₂⟩ := h t hr ht
  exact exact_range hf (relative_low (emb _).injective h₂ hn) (hd.mono hi) (hp.mono hi)

end
end ConjectureE.GeometricCohomology.Lefschetz.Weak
