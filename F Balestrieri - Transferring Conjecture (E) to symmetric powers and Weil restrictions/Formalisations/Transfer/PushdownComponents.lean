import Transfer.WeilBaseChange

/-! # Components of scalar extension through an intermediate field

Let Y be over L, finite over F, and let K/F be arbitrary. The decomposition
of K ⊗ L into fields induces a disjoint cover of Y ×_F K by the schemes
Y ×_L E indexed by the factors E. In characteristic zero, the coefficient
description of restriction of cycles splits the cycle across these pieces.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ZeroCycles.LocalizationFibre
open ConjectureEGeometry.ZeroCycles.Localization
open scoped TensorProduct
namespace ConjectureE.Transfer.Pushdown
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 250000
set_option maxRecDepth 3500

variable {F L : Type} [Field F] [Field L] [Algebra F L]
  (K : Type) [Field K] [Algebra F K] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of L))

local notation "J" => Factor F K L
local notation "E" => FactorField F K L
local notation "T" => K ⊗[F] L
local notation "g" => f ≫ toBase F L
local notation "B" => (tensor_isPullback (K := F) (L := L) K)

attribute [local instance] Weil.rightFactor

theorem rightScalars (j : J) : IsScalarTower F L (E j) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change Ideal.Quotient.mk j.asIdeal (algebraMap F (T) x) =
    Ideal.Quotient.mk j.asIdeal (1 ⊗ₜ[F] (algebraMap F L x))
  rw [Algebra.TensorProduct.algebraMap_apply']

attribute [local instance] rightScalars

/-- The structure map to the spectrum of the tensor product. -/
def tensorBase : extended K (g) ⟶ Spec (.of (T)) :=
  (B).lift (structureMap K (g)) (projection K (g) ≫ f)
    (by rw [Category.assoc]; exact pullback.condition.symm)

theorem tensorBase_left : tensorBase (F := F) K f ≫ toBase K (T) = structureMap K (g) :=
  (B).lift_fst ..

theorem tensorBase_right : tensorBase (F := F) K f ≫ tensorToSource K =
    projection K (g) ≫ f := (B).lift_snd ..

theorem tensorBase_square : IsPullback (tensorBase (F := F) K f) (projection K (g))
    (tensorToSource K) f := by
  apply IsPullback.of_right _ (tensorBase_right K f) B
  change IsPullback (tensorBase (F := F) K f ≫ toBase K (T)) (projection K (g))
    (toBase F K) (g)
  rw [tensorBase_left]
  exact (IsPullback.of_hasPullback (g) (toBase F K)).flip

variable (j : Factor F K L)

/-- The closed component labelled by a maximal ideal. -/
def component : extended (E j) f ⟶ extended K (g) :=
  pullback.lift (projection (E j) f) (structureMap (E j) f ≫ toBase K (E j)) (by
    rw [← Category.assoc]
    rw [show projection (E j) f ≫ f =
      structureMap (E j) f ≫ toBase L (E j) from pullback.condition,
      Category.assoc,Category.assoc]
    exact congrArg (structureMap (E j) f ≫ ·)
      ((ConjectureEGeometry.WeilEvaluation.fieldExtensionMap_comp (k := F) L (E j)).trans
        (ConjectureEGeometry.WeilEvaluation.fieldExtensionMap_comp (k := F) K (E j)).symm))

@[reassoc] theorem component_source :
    component K f j ≫ projection K (g) = projection (E j) f := pullback.lift_fst ..

@[reassoc] theorem component_target :
    component K f j ≫ structureMap K (g) = structureMap (E j) f ≫ toBase K (E j) :=
  pullback.lift_snd ..

abbrev quotient : Spec (.of (E j)) ⟶ Spec (.of (T)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk j.asIdeal))

theorem quotient_left : quotient K j ≫ toBase K (T) = toBase K (E j) := by
  unfold quotient toBase
  rw [← Spec.map_comp]
  rfl

theorem quotient_right : quotient K j ≫ tensorToSource K = toBase L (E j) := by
  unfold quotient tensorToSource toBase
  rw [← Spec.map_comp]
  rfl

theorem component_tensor : component K f j ≫ tensorBase K f =
    structureMap (E j) f ≫ quotient K j := by
  apply (B).hom_ext
  · rw [Category.assoc,Category.assoc]
    change component K f j ≫ tensorBase (F := F) K f ≫ toBase K (T) =
      structureMap (E j) f ≫ quotient K j ≫ toBase K (T)
    rw [tensorBase_left,quotient_left,component_target]
  · rw [Category.assoc,Category.assoc,tensorBase_right,quotient_right,
      component_source_assoc]
    exact pullback.condition

theorem component_square : IsPullback (component K f j) (structureMap (E j) f)
    (tensorBase K f) (quotient K j) := by
  apply IsPullback.of_right _ (component_tensor K f j) (tensorBase_square K f).flip
  rw [component_source,quotient_right]
  exact IsPullback.of_hasPullback f (toBase L (E j))

instance component_closed : IsClosedImmersion (component K f j) :=
  MorphismProperty.of_isPullback (component_square K f j).flip
    (IsClosedImmersion.spec_of_quotient_mk (R := .of (T)) j.asIdeal)

theorem quotient_label (x : Spec (.of (E j))) :
    PrimeSpectrum.asIdeal (quotient K j x) = j.asIdeal := by
  let t := PrimeSpectrum.comap (Ideal.Quotient.mk j.asIdeal) x
  change t.asIdeal = j.asIdeal
  exact (Ideal.IsMaximal.eq_of_le inferInstance t.isPrime.ne_top
    (j.asIdeal.mk_ker.symm.trans_le (Ideal.ker_le_comap (Ideal.Quotient.mk j.asIdeal)))).symm

theorem component_range (t : extended K (g)) :
    t ∈ Set.range (component K f j) ↔
      PrimeSpectrum.asIdeal (tensorBase (F := F) K f t) = j.asIdeal := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [← Scheme.Hom.comp_apply,component_tensor,Scheme.Hom.comp_apply,quotient_label]
  · intro h
    let x := IsLocalRing.closedPoint (E j)
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback (component_square K f j) t x
      (PrimeSpectrum.ext (h.trans (quotient_label K j x).symm))
    exact ⟨z,hz⟩

open ConjectureEGeometry.EtaleCurvePullback
open ConjectureEGeometry.ZeroCycles (pushforward imagePoint)
open FreeAbelianGroup (coeff)

variable [CharZero F] [CharZero L] [Module.Finite F L] [LocallyOfFiniteType f] [LocallyOfFiniteType (f ≫ toBase F L)]

/-- Restriction to K of a cycle on an L-scheme viewed over F is the
sum of its restrictions to the field factors of K ⊗ L. -/
theorem baseChange_components (z : ZeroCycle Y) :
    baseChange K (g) z = ∑ i : J, pushforward (component K f i) (baseChange (E i) f z) := by
  classical
  letI : IsArtinianRing (T) := isArtinian_of_tower K inferInstance
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro t
  change coeff t (baseChange K (g) z) = coeff t _
  let a := tensorBase (F := F) K f t.val
  let i : J := ⟨PrimeSpectrum.asIdeal a,(IsArtinianRing.isPrime_iff_isMaximal _).mp
    (PrimeSpectrum.isPrime a)⟩
  letI : Field (E i) := factorField F K L i
  letI : Algebra L (E i) := Weil.rightFactor i
  rw [map_sum,Finset.sum_eq_single i]
  · obtain ⟨s,hs⟩ := closedPointPreimage (component K f i) t
      ((component_range K f i _).mpr rfl)
    rw [← hs,coeff_push_on,Weil.coeff_baseChange (g),Weil.coeff_baseChange (L := E i) f]
    change Weil.multiplicity z ((component K f i ≫ projection K (g)) s.val) = _
    rw [component_source]
  · intro k _ h
    exact coeff_push_off _ _ (fun ht => h
      (MaximalSpectrum.ext ((component_range K f k t.val).mp ht).symm)) _
  · simp

end
end ConjectureE.Transfer.Pushdown
