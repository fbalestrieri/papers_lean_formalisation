import ConjectureE.GeometricCohomology.SeparateUnits

/-! # Extending regularity from generalisations to an open neighbourhood -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder
open scoped nonZeroDivisors
namespace ConjectureE.Divisor
open CurveMap Infinitesimal SheafLift UniqueFactorizationMonoid
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} [IsIntegral X] {x y : X}
    {a b : X.functionFieldˣ} {s t : Set X}

open TopologicalSpace

omit [IsIntegral X] in
theorem spread_inclusion [NoetherianSpace X] (hs : IsOpen s) (ht : IsOpen t)
    (h : ∀ y ∈ s, y ⤳ x → y ∈ t) : ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, y ∈ s → y ∈ t := by
  let Z := tᶜ
  have hc : IsClosed Z := ht.isClosed_compl
  haveI : QuasiSober Z := hc.isClosedEmbedding_subtypeVal.quasiSober
  let W := {C ∈ irreducibleComponents Z | ∃ z ∈ C, z.val ∈ s}
  have hw : W.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ e => e.1
  let A := ⋃ C ∈ W, Subtype.val '' C
  have hA : IsClosed A := hw.isClosed_biUnion fun C hC =>
    hc.isClosedMap_subtype_val _ (isClosed_of_mem_irreducibleComponents _ hC.1)
  refine ⟨⟨Aᶜ,hA.isOpen_compl⟩, ?_, ?_⟩
  · intro hx
    obtain ⟨C, ⟨hC, z, hz, hz'⟩, w, hw, rfl⟩ := Set.mem_iUnion₂.mp hx
    have hg := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hC)
    exact hC.1.genericPoint.property (h _
      (((hg.specializes hz).map continuous_subtype_val).mem_open hs hz')
      ((hg.specializes hw).map continuous_subtype_val))
  · intro y hy hy'
    by_contra e
    let z : Z := ⟨y,e⟩
    exact hy (Set.mem_iUnion₂.mpr ⟨irreducibleComponent z,
      ⟨irreducibleComponent_mem_irreducibleComponents z, z, mem_irreducibleComponent, hy'⟩,
      z, mem_irreducibleComponent, rfl⟩)

theorem spread_regular [NoetherianSpace X] (hs : IsOpen s) (h : a ∈ unitsOver x s) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, y ∈ s → a ∈ Regular y := by
  refine spread_inclusion (t := {y | a ∈ Regular y}) hs ?_ h
  refine isOpen_iff_forall_mem_open.mpr fun y hy => ?_
  obtain ⟨U, hU, e⟩ := regular_near (x := y) (a := a) hy
  exact ⟨U, fun z hz => e z hz, U.isOpen, hU⟩

variable {ι : Type} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (d : ι → X.functionFieldˣ)
  (hd : ∀ i j y, y ∈ U i → y ∈ U j → d i / d j ∈ Regular y)

include hU hd

theorem simultaneous_units (x : X) [UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (F : Finset ι) :
    ∃ b : X.functionFieldˣ, ∀ i ∈ F, d i / b ∈ unitsOver x (U i) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨b, hb⟩ := ih
    let V := ⋃ j ∈ F, U j
    have hV : IsOpen V := isOpen_biUnion (fun j _ => hU j)
    have h : d i / b ∈ unitsOver x (U i ∩ V) := by
      intro y hy H
      obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion₂.mp hy.2
      simpa using (Regular y).mul_mem (hd _ _ _ hy.1 hj') (hb j hj y hj' H)
    obtain ⟨a, ha, c, hc, e⟩ := Subgroup.mem_sup.mp (separate_units (hU i) hV h)
    refine ⟨b * c, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [← div_div, ← e, mul_div_cancel_right]
      exact ha
    intro y hy H
    rw [← div_div]
    exact (Regular y).div_mem (hb j hj y hy H) (hc y (Set.mem_iUnion₂.mpr ⟨j,hj,hy⟩) H)

/-- Over a small neighbourhood of x, all the local equations are
equal up to units to one rational function. -/
theorem local_equation [NoetherianSpace X] (x : X)
    [UniqueFactorizationMonoid (X.presheaf.stalk x)] :
    ∃ (b : X.functionFieldˣ) (W : X.Opens), x ∈ W ∧
      ∀ i y, y ∈ W → y ∈ U i → d i / b ∈ Regular y := by
  classical
  obtain ⟨F, hF⟩ := (NoetherianSpace.isCompact (⋃ i, U i)).elim_finite_subcover U hU
    Set.Subset.rfl
  obtain ⟨b, hb⟩ := simultaneous_units U hU d hd x F
  choose V hV hv using fun (i : F) => spread_regular (hU i.val) (hb _ i.property)
  let W : X.Opens := ⟨⋂ i, (V i : Set X), isOpen_iInter_of_finite fun i => (V i).isOpen⟩
  refine ⟨b, W, Set.mem_iInter.mpr hV, ?_⟩
  intro i y hy hi
  obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_iUnion.mpr ⟨i,hi⟩))
  have h := hv ⟨j,hj⟩ y (Set.mem_iInter.mp hy _) hj'
  simpa using (Regular y).mul_mem (hd _ _ _ hi hj') h

end
end ConjectureE.Divisor
