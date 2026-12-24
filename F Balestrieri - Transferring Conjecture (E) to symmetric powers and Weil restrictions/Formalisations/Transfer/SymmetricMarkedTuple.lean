import Transfer.SymmetricMarkedProduct

/-! # The formula on ordered representatives for the marked-product isomorphism -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ProjectiveQuotient AffineSymmetricPower SymmetricPowerCharts
namespace ConjectureE.Transfer.Configuration.Marked
open Symmetric.Atlas
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 550000
set_option maxRecDepth 3100

variable {k : Type} [Field k] [CharZero k] {n : ℕ}
local notation "G" => (Set.univ : Set (Equiv.Perm (Fin n)))
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type} {X : Scheme} (p : X ⟶ Spec (.of k))
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    (j : Fin (n+1))
local notation "H" => stabilizer j
local notation "s" => quotientStructure p (i := i) G
local notation "ε" => (∅ : Set (Equiv.Perm (Fin n)))
local notation "δ" => (∅ : Set (Equiv.Perm (Fin (n+1))))

omit [CharZero k] in
def deleteAlg {A : Type} [CommRing A] [Algebra k A] :
    fixedChart k A ε →ₐ[k] fixedChart k A δ :=
  ((omitTensor j).comp (fixedChart k A ε).val).codRestrict _ (fun _ _ h => h.elim)

abbrev deleteChart (U : ProjectiveChart i) : chartObj p δ U ⟶ chartObj p ε U :=
  Spec.map (CommRingCat.ofHom (deleteAlg (k := k) (A := sections p U) j).toRingHom)

def deleteTransform : diagram p δ (i := i) ⟶ diagram p ε (i := i) where
  app U := deleteChart p j U
  naturality {U V} f := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    exact Subtype.ext (DFunLike.congr_fun (omitTensor_map j (restriction p (leOfHom f))) b.val)

/-- Ordered deletion of the j-th entry. -/
abbrev delete : globalQuotient p δ (i := i) ⟶ globalQuotient p ε (i := i) :=
  colimMap (deleteTransform p j)

omit [CharZero k] in
@[reassoc] theorem chart_delete (U : ProjectiveChart i) :
    chartInclusion p δ U ≫ delete p j = deleteChart p j U ≫ chartInclusion p ε U :=
  ι_colimMap _ _

omit [CharZero k] in
@[reassoc] theorem delete_entry (l : Fin n) :
    delete p (i := i) j ≫ entry p l = entry p (j.succAbove l) := by
  apply colimit.hom_ext
  intro U
  rw [chart_delete_assoc,entry,entry,chart_forgetGlobal_assoc,chart_forgetGlobal_assoc,
    chart_evaluation,chart_evaluation,markInChart,markInChart]
  simp only [← Category.assoc]
  congr 1
  unfold deleteChart forgetChart markedPointMap
  rw [← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact Subtype.ext (omitTensor_coord (k := k) (A := sections p U) j l a)

omit [CharZero k] in
@[reassoc] theorem residual_ordered :
    forgetGlobal p (i := i) (Set.empty_subset H) ≫ residualTuple p j =
      delete p j ≫ unordered p (Fin n) := by
  apply colimit.hom_ext
  intro U
  rw [chart_forgetGlobal_assoc,chart_residual,chart_delete_assoc,unordered,chart_forgetGlobal,
    ← Category.assoc,← Category.assoc]
  congr 1
  unfold deleteChart forgetChart omitChart
  rw [← Spec.map_comp,← Spec.map_comp]
  rfl

/-- On an ordered tuple, the two components of the isomorphism are
the chosen entry and the orbit of the tuple with that entry removed. -/
theorem representative {T : Scheme} (x : T ⟶ globalQuotient p (i := i) δ) :
    let y := x ≫ forgetGlobal p (Set.empty_subset H) ≫ (productIso p j).hom
    y ≫ pullback.fst p s = x ≫ entry p j ∧
    y ≫ pullback.snd p s = (x ≫ delete p j) ≫ unordered p (Fin n) ∧
    ∀ l, (x ≫ delete p j) ≫ entry p l = x ≫ entry p (j.succAbove l) := by
  dsimp only
  constructor
  · rw [Category.assoc,Category.assoc,productIso_fst]
  constructor
  · rw [Category.assoc,Category.assoc,productIso_snd,residual_ordered,Category.assoc]
  intro l
  rw [Category.assoc,delete_entry]

end
end ConjectureE.Transfer.Configuration.Marked
