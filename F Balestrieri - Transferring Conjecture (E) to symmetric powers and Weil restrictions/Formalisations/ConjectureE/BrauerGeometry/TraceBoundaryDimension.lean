import ConjectureE.BrauerGeometry.TraceLargeExtension

/-! # Codimension of an open domain after flat base change -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]
open RootTrace Purity TopologicalSpace Configuration Third
variable {l n : ℕ}

open Order Topology Divisor
attribute [local instance] specializationOrder

theorem dimension_of_strict {Z : Type} [TopologicalSpace Z] [T0Space Z] [QuasiSober Z]
    (e : Z → T) (he : IsInducing e) (h : ∀ z, height (e z) + 1 + 1 ≤ (↑(l+1+1 : ℕ) : ℕ∞)) :
    topologicalKrullDim Z ≤ l := by
  have strict : StrictMono e :=
    fun _ _ h => lt_of_le_of_ne (Scheme.le_iff_specializes.mpr
      (Specializes.map h.le he.continuous)) (fun e => h.ne (he.injective e))
  rw [topologicalKrullDim,krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Z)),
    krullDim_eq_iSup_height]
  apply iSup_le
  intro z
  have hb := h z
  simp only [Nat.cast_add,Nat.cast_one,ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)] at hb
  have h' := (height_le_height_apply_of_strictMono _ strict z).trans hb
  exact_mod_cast h'

variable [AlgebraicGeometry.IsIntegral X] (j : Y ⟶ X) [IsOpenImmersion j]
  [Nonempty Y] (hj : ∀ t : X, CodimOne t → t ∈ Set.range j)
  {f : T ⟶ X} [Flat f] {a : S ⟶ T} {b : S ⟶ Y} (sq : IsPullback a b f j)
include hj sq

theorem two_steps {z : T} (hz : z ∉ Set.range a) : ∃ t u : T, z < t ∧ t < u := by
  have h : f z ∉ Set.range j := by
    rintro ⟨y,hy⟩
    obtain ⟨v,hv,_⟩ := Scheme.exists_preimage_of_isPullback sq z y hy.symm
    exact hz ⟨v,hv⟩
  have he : f z ≠ genericPoint X := by
    intro he
    apply h
    rw [he]
    exact ((genericPoint_spec X).specializes (Set.mem_univ (j (Classical.arbitrary Y)))).mem_open
      j.isOpenEmbedding.isOpen_range (Set.mem_range_self _)
  have hc : ¬ ∀ t : X, t ⤳ f z → t = genericPoint X ∨ t = f z :=
    fun ht => h (hj _ ⟨he,ht⟩)
  push Not at hc
  obtain ⟨y,hy,hg,hx⟩ := hc
  obtain ⟨t,ht,et⟩ := Flat.generalizingMap f hy
  obtain ⟨u,hu,eu⟩ := Flat.generalizingMap f
    ((genericPoint_spec X).specializes (Set.mem_univ (f t)))
  exact ⟨t,u,lt_of_le_of_ne (Scheme.le_iff_specializes.mpr ht)
    (fun e => hx (et.symm.trans (congrArg f e.symm))),
    lt_of_le_of_ne (Scheme.le_iff_specializes.mpr hu)
    (fun e => hg (et.symm.trans ((congrArg f e).trans eu)))⟩

theorem height_bound (hd : topologicalKrullDim T = n) {z : T} (hz : z ∉ Set.range a) :
    height z + 1 + 1 ≤ n := by
  obtain ⟨t,u,ht,hu⟩ := two_steps j hj sq hz
  have h := height_le_krullDim u
  rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := T)),
    ← topologicalKrullDim,hd] at h
  have h' : height u ≤ n := by exact_mod_cast h
  exact ((add_le_add_left (height_add_one_le ht) 1).trans (height_add_one_le hu)).trans h'

theorem boundary_bound [IsOpenImmersion a]
    (hd : topologicalKrullDim T = ↑(l+1+1)) :
    topologicalKrullDim ((Set.range a)ᶜ : Set T) ≤ l := by
  let Z := ((Set.range a)ᶜ : Set T)
  have hZ : IsClosed Z := a.isOpenEmbedding.isOpen_range.isClosed_compl
  haveI : QuasiSober Z := hZ.isClosedEmbedding_subtypeVal.quasiSober
  exact dimension_of_strict (Subtype.val : Z → T) IsInducing.subtypeVal
    fun z => height_bound j hj sq hd z.property

end
end ConjectureE.BrauerGeometry.Trace
