import ConjectureEGeometry.PrincipalOrders

/-! # Finite support of a principal divisor on an integral noetherian curve -/
namespace ConjectureEGeometry.PrincipalOrders
open AlgebraicGeometry TopologicalSpace Set Order

private theorem no_three_irreducible_closeds {X : Type*} [TopologicalSpace X]
    (hd : topologicalKrullDim X ≤ 1) (A B D : IrreducibleCloseds X)
    (hAB : A < B) (hBD : B < D) : False := by
  let first : LTSeries (IrreducibleCloseds X) := RelSeries.singleton _ A
  let pair := first.snoc B hAB
  have hp : pair.last < D := by simpa [pair] using hBD
  let chain := pair.snoc D hp
  have h := (LTSeries.length_le_krullDim chain).trans hd
  change (2 : WithBot ℕ∞) ≤ 1 at h
  norm_num at h

/-- A proper irreducible closed subset of an irreducible curve is a single point. -/
theorem proper_irreducible_subsingleton {X : Type*} [TopologicalSpace X] [T0Space X]
    [IrreducibleSpace X] (hd : topologicalKrullDim X ≤ 1) {Z : Set X}
    (irr : IsIrreducible Z) (closed : IsClosed Z) (proper : Z ≠ univ) : Z.Subsingleton := by
  let component : IrreducibleCloseds X := ⟨Z, irr, closed⟩
  let total : IrreducibleCloseds X := ⟨univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩
  have component_lt : component < total := lt_of_le_of_ne (show component ≤ total from subset_univ Z)
    (fun h => proper (congrArg SetLike.coe h))
  have closure_eq (x : X) (hx : x ∈ Z) : closure {x} = Z := by
    let pt : IrreducibleCloseds X := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hp : pt ≤ component := closure_minimal (singleton_subset_iff.mpr hx) closed
    have heq : pt = component := by
      by_contra ne
      exact no_three_irreducible_closeds hd pt component total (lt_of_le_of_ne hp ne) component_lt
    exact congrArg SetLike.coe heq
  intro x hx y hy
  exact (inseparable_iff_closure_eq.mpr ((closure_eq x hx).trans (closure_eq y hy).symm)).eq

/-- A proper closed subset of a noetherian irreducible T₀ space of dimension at
most one is finite. Each irreducible component is a singleton. -/
theorem proper_closed_finite {X : Type*} [TopologicalSpace X] [T0Space X] [IrreducibleSpace X]
    [NoetherianSpace X] (hd : topologicalKrullDim X ≤ 1) {Y : Set X}
    (hY : IsClosed Y) (proper : Y ≠ univ) : Y.Finite := by
  obtain ⟨parts, hparts, closed, irr, union_eq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hY
  rw [union_eq]
  refine hparts.sUnion fun Z hZ => (proper_irreducible_subsingleton hd (irr Z hZ) (closed Z hZ) ?_).finite
  intro h
  apply proper
  apply Set.eq_univ_of_univ_subset
  rw [← h, union_eq]
  exact Set.subset_sUnion_of_mem hZ

/-- Every nonzero rational function is represented by a stalk unit at every point
of a single open neighbourhood of the generic point. -/
theorem unit_on_open (X : Scheme) [IsIntegral X] (f : X.functionFieldˣ) :
    ∃ U : X.Opens, genericPoint X ∈ U ∧ ∀ x ∈ U, ∃ u : (X.presheaf.stalk x)ˣ,
      algebraMap (X.presheaf.stalk x) X.functionField (u : _) = (f : _) := by
  obtain ⟨V, hV, s, hs⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) (f : X.functionField)
  haveI : Nonempty V := ⟨⟨_, hV⟩⟩
  refine ⟨X.basicOpen s, (X.mem_basicOpen s _ hV).mpr (hs ▸ f.isUnit), ?_⟩
  intro x hx
  obtain ⟨hxV, hxunit⟩ := (X.mem_basicOpen'' s x).mp hx
  obtain ⟨u, hu⟩ := hxunit
  refine ⟨u, ?_⟩
  rw [hu]
  have spec : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have germ := X.presheaf.germ_stalkSpecializes_apply hxV spec s
  exact germ.trans hs

private theorem support_in_proper_closed (C : Curve) (f : C.scheme.functionFieldˣ) :
    ∃ Z : Set C.scheme, IsClosed Z ∧ Z ≠ univ ∧ Function.support (fun x => order C x f) ⊆ Z := by
  obtain ⟨U, hU, localUnit⟩ := unit_on_open C.scheme f
  refine ⟨(U : Set C.scheme)ᶜ, U.isOpen.isClosed_compl, ?_, ?_⟩
  · intro h
    have hx : genericPoint C.scheme ∈ ((U : Set C.scheme)ᶜ) := h ▸ Set.mem_univ _
    exact hx hU
  · intro x hx hxU
    obtain ⟨u, hu⟩ := localUnit x hxU
    exact hx (order_eq_zero_of_unit C x f u hu)

/-- The nonzero orders of a rational function on a noetherian integral curve
form a finite set. This statement includes singular closed points. -/
theorem order_support_finite (C : Curve) (f : C.scheme.functionFieldˣ) :
    (Function.support (fun x => order C x f)).Finite := by
  obtain ⟨Z, closed, proper, subset⟩ := support_in_proper_closed C f
  exact (proper_closed_finite C.dimension.le closed proper).subset subset

/-- The finite support restricted to the closed points, suitable for forming
the zero-cycle of a rational function. -/
theorem closed_order_support_finite (C : Curve) (f : C.scheme.functionFieldˣ) :
    (Function.support (fun x : ↥(closedPoints C.scheme) => order C x.val f)).Finite :=
  (order_support_finite C f).preimage Subtype.val_injective.injOn

end ConjectureEGeometry.PrincipalOrders
