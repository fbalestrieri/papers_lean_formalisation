import Transfer.SymmetricBijectionSupport
import ConjectureE.SymmetricModels.CorrespondenceFibreSupport

/-! # The bijection in §3 between configurations and reduced zero-cycles -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer.Configuration
open GeometricModels ZeroCycle SheafLift Symmetric.Atlas
open FreeAbelianGroup (coeff)
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra MarkedCycleFibre.algebra
  MarkedCycleFibre.finite MarkedCycleFibre.closed
variable {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    {m : ℕ} {X : Scheme.{0}}

variable {σ : Type} {p : X ⟶ space k} [IsProper p]
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    {l : Fin m}
local notation "ε" => (∅ : Set (Equiv.Perm (Fin m)))
local notation "P" => globalQuotient p (i := i) ε
local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "C" => configurationStructure p (i := i) (Fin m)
local notation "R" => unordered p (i := i) (Fin m)
local notation "Ω" => AlgebraicClosure K
local notation "ρ"  => toBase K Ω

local notation "G" => Weil.geometric (structureMap K p) Ω
section Unique

/-- The support is intrinsic to the configuration, independent even of
the choice of the marked coordinate. -/
theorem fibre_unique {l' : Fin m} {Z' : Finset (ClosedPoint (extended K p))}
    {u : space K ⟶ (W).toScheme} {Z : Finset (ClosedPoint (extended K p))}
    (B : MarkedCycleFibre p (i := i) K m l u Z)
    (B' : MarkedCycleFibre p (i := i) K m l' u Z') : Z = Z' := by
  obtain ⟨z,hz,hi⟩ := SymmetricMap.ordered_lift u ρ
  obtain ⟨e,he⟩ := geometric_labels B z hz hi
  obtain ⟨e',he'⟩ := geometric_labels B' z hz hi
  have E (j : Fin m) : (e j).val = (e' j).val := by
    refine Subtype.ext (pullback.hom_ext ?_ ?_)
    · exact (he j).trans (he' j).symm
    exact (e j).val.property.trans (e' j).val.property.symm
  ext x
  obtain ⟨a,rfl⟩ := (G).onto x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := e.surjective ⟨a,hx⟩
    have h : (e' j).val = a := (E j).symm.trans (congrArg Subtype.val hj)
    exact h ▸ (e' j).property
  intro hx
  obtain ⟨j,hj⟩ := e'.surjective ⟨a,hx⟩
  have h : (e j).val = a := (E j).trans (congrArg Subtype.val hj)
  exact h ▸ (e j).property

/-- Two configurations with the same marked cycle become the same
unordered tuple over the algebraic closure, hence agree over K. -/
theorem point_unique {l' : Fin m} {u' : space K ⟶ (W).toScheme}
    {u : space K ⟶ (W).toScheme} {Z : Finset (ClosedPoint (extended K p))}
    (B : MarkedCycleFibre p (i := i) K m l u Z)
    (B' : MarkedCycleFibre p (i := i) K m l' u' Z) : u = u' := by
  haveI : Nonempty (Fin m) := ⟨l⟩
  haveI : Surjective ρ := ⟨Function.surjective_to_subsingleton _⟩
  haveI : Flat ρ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  obtain ⟨z,hz,hi⟩ := SymmetricMap.ordered_lift u ρ
  obtain ⟨z',hz',hi'⟩ := SymmetricMap.ordered_lift u' ρ
  obtain ⟨e,he⟩ := geometric_labels B z hz hi
  obtain ⟨e',he'⟩ := geometric_labels B' z' hz' hi'
  apply (cancel_mono (W).ι).mp
  rw [← cancel_epi ρ,← hz,← hz']
  apply (ordered_fibre p _ _).mpr
  refine ⟨e'.trans e.symm,fun j => ?_⟩
  rw [← he',← he,Equiv.trans_apply,Equiv.apply_symm_apply]

end Unique

/-- The extension-valued points of the open configuration scheme. -/
abbrev Points (p : X ⟶ space k) {σ : Type}
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion i]
    (m : ℕ) (K : Type) [Field K] [Algebra k K] :=
  {u : space K ⟶ (globalConfiguration p (i := i) (Fin m)).toScheme //
    u ≫ configurationStructure p (i := i) (Fin m) = toBase k K}

/-- Degree m zero-cycles without multiplicities. In characteristic zero
all their residue fields are separable. -/
abbrev ReducedCycles (p : X ⟶ space k) [IsProper p] (m : ℕ) (K : Type) [Field K]
    [Algebra k K] :=
  {z : ZeroCycle (extended K p) // degree (structureMap K p) z = m ∧
    ∃ Z : Finset (ClosedPoint (extended K p)), reduced Z = z}

variable (l : Fin m) (u : Points p i m K)

/-- The marked fibre, viewed as its fundamental zero-cycle on X_K. -/
def Λ : ReducedCycles p m K :=
  let Z := configuration_support (p := p) (i := i) l u.val u.property
  ⟨reduced Z.choose,Z.choose_spec.1,Z.choose,rfl⟩

omit [CharZero k] [CharZero K] in
theorem Λ_has_fibre :
    ∃ Z : Finset (ClosedPoint (extended K p)), reduced Z = (Λ l u).val ∧
      Nonempty (MarkedCycleFibre p (i := i) K m l u.val Z) := by
  let Z := configuration_support (p := p) (i := i) l u.val u.property
  exact ⟨Z.choose,rfl,Z.choose_spec.2⟩

theorem Λ_eq {l' : Fin m} {Z : Finset (ClosedPoint (extended K p))}
    (B : MarkedCycleFibre p (i := i) K m l' u.val Z) : (Λ l u).val = reduced Z := by
  obtain ⟨Z',hZ',⟨B'⟩⟩ := Λ_has_fibre l u
  exact hZ'.symm.trans (congrArg reduced (fibre_unique B' B))

theorem Λ_fibreCycle {l' : Fin m} {Z : Finset (ClosedPoint (extended K p))}
    (B : MarkedCycleFibre p (i := i) K m l' u.val Z) :
    (Λ l u).val = PrincipalDegree.fibreCycle K B.ring B.immersion :=
  (Λ_eq l u B).trans B.cycle_eq.symm

theorem Λ_independent (l' : Fin m) : Λ l u = Λ l' u := by
  obtain ⟨Z,hZ,⟨B⟩⟩ := Λ_has_fibre l' u
  exact Subtype.ext ((Λ_eq l u B).trans hZ)

theorem Λ_iff (Z : Finset (ClosedPoint (extended K p))) :
    (Λ l u).val = reduced Z ↔ Nonempty (MarkedCycleFibre p (i := i) K m l u.val Z) := by
  constructor
  · intro h
    obtain ⟨Z',hZ',B'⟩ := Λ_has_fibre l u
    exact reduced_injective (hZ'.trans h) ▸ B'
  rintro ⟨B⟩
  exact Λ_eq l u B

theorem Λ_bijective : Function.Bijective (Λ (p := p) (i := i) (K := K) l) := by
  constructor
  · intro x y he
    obtain ⟨Z,hZ,⟨B⟩⟩ := Λ_has_fibre l x
    rw [he] at hZ
    obtain ⟨B'⟩ := (Λ_iff l y Z).mp hZ.symm
    exact Subtype.ext (point_unique B B')
  rintro ⟨_,hd,Z,rfl⟩
  rw [degree_eq_degree] at hd
  obtain ⟨x,hx,⟨B⟩⟩ := exists_fixedConfiguration p (i := i) K m l
    (Nat.zero_lt_of_lt l.isLt) Z hd
  exact ⟨⟨x,hx⟩,Subtype.ext (Λ_eq l ⟨x,hx⟩ B)⟩

/-- The configuration bijection of §3, prior to Lemma 3.3. -/
def configurationEquiv : Points p i m K ≃ ReducedCycles p m K :=
  Equiv.ofBijective (Λ l) (Λ_bijective l)

/-- The bijection depends only on the unmarked open configuration. -/
theorem configurationEquiv_independent (l' : Fin m) :
    configurationEquiv (p := p) (i := i) (K := K) l = configurationEquiv l' :=
  Equiv.ext fun a => Λ_independent l a l'

/-- The inverse sends a reduced cycle to the unique configuration
whose marked fibre evaluates to that cycle. -/
theorem configurationEquiv_symm_iff (z : ReducedCycles p m K)
    {Z : Finset (ClosedPoint (extended K p))} (hz : z.val = reduced Z) :
    (configurationEquiv l).symm z = u ↔
      Nonempty (MarkedCycleFibre p (i := i) K m l u.val Z) := by
  rw [Equiv.symm_apply_eq,eq_comm,← Subtype.val_inj,hz]
  exact Λ_iff l u Z

end
end ConjectureE.Transfer.Configuration
