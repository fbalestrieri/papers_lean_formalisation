import ConjectureE.Ultra.UltraModel

/-! # Vanishing in an infinite family of local fields -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift ConjectureEGeometry.EtaleBrauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

/-- A cyclic field extension, the smaller subextension used for
the two lifting tests, and its integral model. -/
structure Stage (K : Type) [Field K] (n : ℕ) where
  L : Type
  H : Type
  [fieldL : Field L]
  [fieldH : Field H]
  [algL : Algebra K L]
  [algH : Algebra K H]
  [ext : Algebra L H]
  [scalarCompatibility : IsScalarTower K L H]
  [finL : FiniteDimensional K L]
  [galL : IsGalois K L]
  [finH : FiniteDimensional K H]
  [galH : IsGalois K H]
  g : H ≃ₐ[K] H
  gen : ∀ h, h ∈ Subgroup.zpowers g
  deg : Module.finrank K H = Module.finrank K L * n
  model : Model (g.restrictNormal L)

attribute [instance] Stage.fieldL Stage.fieldH Stage.algL Stage.algH Stage.ext Stage.scalarCompatibility
  Stage.finL Stage.galL Stage.finH Stage.galH

def HasStages {K : Type} [Field K] (integ : K → Prop) : Prop :=
  ∀ n d : ℕ+, ∃ S : Stage K n, S.model.degree = d ∧
    ∀ t, integ t → S.model.Contains t

variable {ι k : Type} [Field k] {X : Scheme.{0}} {K : ι → Type} [∀ i, Field (K i)]

theorem common_chart [Infinite ι] [CompactSpace X] (x : ∀ i, space (K i) ⟶ X) :
    ∃ (e : ℕ ↪ ι) (W : Scheme.{0}) (_ : IsAffine W) (u : W ⟶ X) (_ : IsOpenImmersion u)
      (z : ∀ i, space (K (e i)) ⟶ W), ∀ i, z i ≫ u = x (e i) := by
  let C := X.affineCover.finiteSubcover
  have H (i : ι) : ∃ a : C.I₀, Set.range (x i) ⊆ Set.range (C.f a) := by
    obtain ⟨a,y,h⟩ := C.exists_eq (x i (IsLocalRing.closedPoint (K i)))
    refine ⟨a,?_⟩
    rintro _ ⟨t,rfl⟩
    exact ⟨y,h.trans (congrArg (x i) (Subsingleton.elim _ t))⟩
  choose a ha using H
  obtain ⟨b,hb⟩ := Finite.exists_infinite_fiber a
  let e := Infinite.natEmbedding (a ⁻¹' {b})
  let f := e.trans (Function.Embedding.subtype (a ⁻¹' {b}))
  have hf (i : ℕ) : Set.range (x (f i)) ⊆ Set.range (C.f b) := by
    have eq : a (f i) = b := (e i).2
    rw [← eq]
    exact ha (f i)
  exact ⟨f,C.X b,inferInstance,C.f b,inferInstance,
    fun i => IsOpenImmersion.lift _ _ (hf i),fun i => IsOpenImmersion.lift_fac ..⟩

/-- An infinite list of bad evaluations would yield a sequence
in one chart on which the cyclic tests succeed along an ultrafilter. -/
theorem exists_vanishing [Infinite ι] [CharZero k] (p : X ⟶ space k) [IsProper p]
    (j : ∀ i, k →+* K i) (x : ∀ i, space (K i) ⟶ X)
    (hx : ∀ i, x i ≫ p = spec (j i))
    (integ : ∀ i, K i → Prop) (hi : ∀ t, ∀ᶠ i in cofinite, integ i (j i t))
    (hs : ∀ i, HasStages (integ i)) (b : Brauer.Br X) :
    ∃ i, brauerPullback (x i) b = 0 := by
  haveI : IsNoetherian X := (AlgebraicGeometry.isNoetherian_iff _).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian p,QuasiCompact.compactSpace_of_compactSpace p⟩
  obtain ⟨e,W,hW,u,hu,z,hz⟩ := common_chart x
  obtain ⟨n,hn,hb⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (Brauer.torsion b)
  obtain ⟨D,hD⟩ := cyclic_diagram p b hn hb
  choose S hd ht using fun i : ℕ => hs (e i) ⟨n,hn⟩ ⟨i.factorial,Nat.factorial_pos i⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hev := eventual_soluble U p D u (fun i => j (e i)) z
    (fun i => (S i).g.restrictNormal (S i).L)
    (by intro i; rw [← Category.assoc,hz,hx]) (fun i => (S i).model)
    (by
      intro t
      have h := e.injective.tendsto_cofinite.eventually (hi t)
      rw [Nat.cofinite_eq_atTop] at h
      filter_upwards [h.filter_mono hU] with i h
      exact ht i _ h)
    (by
      intro m
      filter_upwards [(eventually_ge_atTop m).filter_mono hU] with i h
      rw [hd]
      exact Nat.factorial_dvd_factorial h)
  obtain ⟨i,h⟩ := hev.exists
  rw [hz] at h
  exact ⟨e i,hD (S i).g (S i).gen (S i).deg _ h⟩

end
end ConjectureE.Ultra
