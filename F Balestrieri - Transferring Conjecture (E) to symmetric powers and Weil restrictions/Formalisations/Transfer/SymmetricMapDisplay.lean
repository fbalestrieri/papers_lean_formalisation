import Transfer.SymmetricMapMarked
import Transfer.SymmetricMapWeil

/-! # The norm of a tuple with a prescribed reduced zero-cycle -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer.SymmetricMap
open ZeroCycle SheafLift Symmetric.Atlas
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k L K F M : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Field K]
    [Field F] [Field M] [Algebra L K] [Module.Finite L K] [Algebra L F]
    {m : ℕ} {X Y S T : Scheme.{0}}

open ConjectureEGeometry.ZeroCycles.Localization (Factor FactorField)
open ConjectureEGeometry.ZeroCycles (extensionProjection extensionStructure)
attribute [local instance] Weil.rightFactor Weil.factorCharZero
variable [Algebra k L] [CharZero K] [Algebra L M] {σ ι : Type} [Fintype ι] [DecidableEq ι]
    (p : X ⟶ space k) (s : Y ⟶ space K)
    (a : Y ⟶ X) (ha : a ≫ p = s ≫ toBase L K ≫ toBase k L)
    (b : Module.Basis ι L K)
    (j : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]
local notation "W" => ProjectiveWeil.structureMap b s (i := j)
local notation "ε" => ProjectiveWeil.evaluation b s (i := j)
local notation "J" => Factor L M K
local notation "B" => FactorField L M K
local notation "C" => Weil.TensorFactors.canonical L K M

attribute [local instance] MarkedCycleFibre.algebra MarkedCycleFibre.finite MarkedCycleFibre.closed
variable {τ : Type} {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule τ k)}
    [IsClosedImmersion i] [IsProper p] [Algebra k M] {l : Fin m}
    {u : space M ⟶ (globalConfiguration p (i := i) (Fin m)).toScheme}
    {Z : Finset (ClosedPoint (extended M p))}

/-- Equality of ordinary cycles suffices to recover the configuration.
This is the geometric comparison used before applying the graph action. -/
theorem display_of_cycle (x : ∀ r : J, RationalPoint (structureMap (B r) s))
    (H : MarkedCycleFibre p (i := i) M m l u Z)
    (f : ∀ r : J, space (B r) ⟶ extended M p) [∀ r, LocallyOfFiniteType (f r)]
    (hf : ∀ r, f r ≫ structureMap M p = toBase M (B r))
    (hf' : ∀ r, f r ≫ ZeroCycle.projection M p = (x r).val ≫ ZeroCycle.projection (B r) s ≫ a)
    (hc : letI := LocallyOfFiniteType.jacobsonSpace (structureMap M p)
          ∑ r : J, ofFieldPoint (f r) = ∑ z ∈ Z, point z) :
    (weil p s a ha b j).Displays i (Weil.localPoint b s j x) u := by
  let Ω := AlgebraicClosure M
  let η := IsScalarTower.toAlgHom L M Ω
  let w := Spec.map (CommRingCat.ofHom η.toRingHom)
  let t := Weil.localPoint b s j x
  have ht : (w ≫ t.val ≫ ZeroCycle.projection M W) ≫ W = toBase L Ω := by
    rw [Category.assoc,Category.assoc,show ZeroCycle.projection M W ≫ W =
      structureMap M W ≫ toBase L M from pullback.condition,
      ← Category.assoc t.val,t.property,Category.id_comp]
    exact arrows η
  obtain ⟨z,hz,hz'⟩ := ordered_lift u w
  refine ⟨Ω,inferInstance,inferInstance,inferInstance,η,ht,z,hz,hz',?_⟩
  intro t'
  obtain ⟨c,hc₁,hc₂⟩ := marking H w z hz t'
  haveI := LocallyOfFiniteType.jacobsonSpace (structureMap M p)
  obtain ⟨r,e,he⟩ := covered f M H.immersion (hc.trans H.cycle_eq.symm) c
  have he' : e ≫ toBase M (B r) = w := by
    rw [← hf,← Category.assoc,he,Category.assoc,hc₁]
  obtain ⟨α,hα⟩ := value_factor p s a ha b j x r e w he' ht
  exact ⟨α,by rw [hα,← hf',← Category.assoc e,he,Category.assoc,hc₂]⟩

end
end ConjectureE.Transfer.SymmetricMap
