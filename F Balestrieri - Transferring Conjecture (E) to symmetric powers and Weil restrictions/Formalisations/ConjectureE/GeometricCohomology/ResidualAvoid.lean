import ConjectureE.GeometricCohomology.ProjectionGraph

/-! # Separating the residual sheets from the closed subset -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Purity

open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace
variable {k : Type} [Field k] [CharZero k]

variable {P R U W : Scheme.{0}}

/-- The complement of a clopen section, as a second clopen immersion. -/
theorem complement (u : W ⟶ P) [IsOpenImmersion u] [IsClosedImmersion u] :
    ∃ (R : Scheme.{0}) (v : R ⟶ P) (_ : IsOpenImmersion v),
      IsClosedImmersion v ∧ IsCompl u.opensRange v.opensRange ∧
        ∀ z, v z ∉ Set.range u := by
  let V : P.Opens := ⟨(Set.range u)ᶜ, u.isClosedMap.isClosed_range.isOpen_compl⟩
  refine ⟨V, V.ι, inferInstance, .of_isPreimmersion _ ?_, ?_, fun z => z.property⟩
  · rw [V.range_ι]
    exact u.isOpenMap.isOpen_range.isClosed_compl
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff, ← Opens.coe_inj, ← Opens.coe_inj,
      Opens.coe_inf, Opens.coe_sup, Opens.coe_top, Opens.coe_bot]
    change Set.range u ∩ Set.range V.ι = ∅ ∧ Set.range u ∪ Set.range V.ι = Set.univ
    rw [V.range_ι]
    exact ⟨Set.inter_compl_self _, Set.union_compl_self _⟩

/-- On the residual sheets the whole fibre is already in the domain
of the class. The residue condition prevents a second point over the
same pair of points in the fibre product. -/
theorem avoid (f : X ⟶ Y) (a : W ⟶ X) (j : S ⟶ X)
    (t : W) [Mono (X.fromSpecResidueField (a t) ≫ f)]
    (hp : ∀ b : X, b ∉ Set.range j → f b = f (a t) → b = a t)
    (v : R ⟶ pullback (a ≫ f) f) (hv : ∀ z, v z ∉ Set.range (graph f a)) :
    ∀ z : R, (v ≫ pullback.fst (a ≫ f) f) z = t →
      (v ≫ pullback.snd (a ≫ f) f) z ∈ Set.range j := by
  intro z hz
  change pullback.fst (a ≫ f) f (v z) = t at hz
  by_contra hn
  have he : pullback.snd (a ≫ f) f (v z) = a t := by
    apply hp _ hn
    rw [← hz]
    exact congrArg (fun m : pullback (a ≫ f) f ⟶ Y => m (v z)) pullback.condition.symm
  haveI : Mono (X.fromSpecResidueField (pullback.snd (a ≫ f) f (v z)) ≫ f) := by
    rw [he]; infer_instance
  exact hv z (mem_graph f a _ (he.trans (congrArg a hz).symm))

/-- Shrink around the chosen point so that the residual sheets map
into the domain of the class. Simultaneously stay in a prescribed
neighbourhood in the base. -/
theorem avoid_near (r : R ⟶ W) [IsFinite r] (g : R ⟶ X) (j : S ⟶ X)
    [IsOpenImmersion j] (w : W ⟶ Y) (i : U ⟶ Y) [IsOpenImmersion i]
    (t : W) (ht : w t ∈ Set.range i) (h : ∀ z : R, r z = t → g z ∈ Set.range j) :
    ∃ (T : Scheme.{0}) (l : T ⟶ W) (b : T ⟶ U) (c : pullback l r ⟶ S),
      IsOpenImmersion l ∧ t ∈ Set.range l ∧ b ≫ i = l ≫ w ∧
      c ≫ j = pullback.snd _ _ ≫ g := by
  let Z := g ⁻¹' (Set.range j)ᶜ
  have hc : IsClosed (r '' Z) :=
    r.isClosedMap Z (j.isOpenMap.isOpen_range.isClosed_compl.preimage g.continuous)
  let A : W.Opens := ⟨(r '' Z)ᶜ ∩ w ⁻¹' Set.range i,
    hc.isOpen_compl.inter (i.isOpenMap.isOpen_range.preimage w.continuous)⟩
  have ha : t ∈ A := ⟨fun ⟨z, hz, he⟩ => hz (h z he), ht⟩
  have hb : Set.range (A.ι ≫ w) ⊆ Set.range i := by
    rintro _ ⟨x, rfl⟩
    exact x.property.2
  have hd : Set.range (pullback.snd A.ι r ≫ g) ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    by_contra hx
    apply (pullback.fst A.ι r x).property.1
    exact ⟨pullback.snd A.ι r x, hx, congrArg (fun m : pullback A.ι r ⟶ W => m x)
      pullback.condition.symm⟩
  exact ⟨A, A.ι, IsOpenImmersion.lift i _ hb, IsOpenImmersion.lift j _ hd, inferInstance,
    ⟨⟨t, ha⟩, rfl⟩, IsOpenImmersion.lift_fac .., IsOpenImmersion.lift_fac ..⟩

end
end ConjectureE.SheafLift.Purity
