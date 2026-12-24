import ConjectureE.BrauerGeometry.ProductDistinct

/-! # The ordered configuration, its geometric fibres and orderings -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

/-- The ordered configuration as the open in the Cartesian power, with
finite étale map to its space of unordered configurations. -/
structure Ordered (p : X ⟶ space k) (s : V ⟶ space k) (ι : Type)
    [Fintype ι] [DecidableEq ι] where
  P : Scheme.{0}
  b : P ⟶ space k
  π : ι → (P ⟶ X)
  product : BrauerGeometry.Ordered.Product p b π
  U : Scheme.{0}
  j : U ⟶ P
  [immersion : IsOpenImmersion j]
  distinct : BrauerGeometry.Ordered.Distinct j π
  q : U ⟶ V
  [finite : IsFinite q]
  [etale : Etale q]
  [surjective : Surjective q]
  «over» : q ≫ s = j ≫ b
  fibre : ∀ {L : Type} [Field L] (x y : space L ⟶ U), x ≫ q = y ≫ q ↔
    ∃ σ : Equiv.Perm ι, ∀ i, y ≫ j ≫ π i = x ≫ j ≫ π (σ i)

namespace Ordered
attribute [instance] immersion finite etale surjective
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : X ⟶ space k} {s : V ⟶ space k}
    (D : Ordered p s ι)

theorem injective (x : space L ⟶ D.U) :
    Function.Injective (fun i => x ≫ D.j ≫ D.π i) := by
  simpa only [Category.assoc] using (D.distinct L (x ≫ D.j)).mp
    (by rintro _ ⟨z,rfl⟩; exact ⟨x z,rfl⟩)

theorem lift_range (t : space L ⟶ space k) (v : ι → (space L ⟶ X))
    (hv : ∀ i, v i ≫ p = t) (h : Function.Injective v) :
    Set.range (D.product.lift t v hv) ⊆ Set.range D.j := by
  apply (D.distinct L _).mpr
  simpa only [D.product.lift_proj] using h

def lift (t : space L ⟶ space k) (v : ι → (space L ⟶ X))
    (hv : ∀ i, v i ≫ p = t) (h : Function.Injective v) :=
  IsOpenImmersion.lift D.j _ (D.lift_range t v hv h)

theorem lift_j (t : space L ⟶ space k) (v : ι → (space L ⟶ X))
    (hv : ∀ i, v i ≫ p = t) (h : Function.Injective v) :
    D.lift t v hv h ≫ D.j = D.product.lift t v hv :=
  IsOpenImmersion.lift_fac ..

theorem lift_eval (t : space L ⟶ space k) (v : ι → (space L ⟶ X))
    (hv : ∀ i, v i ≫ p = t) (h : Function.Injective v) (i : ι) :
    D.lift t v hv h ≫ D.j ≫ D.π i = v i := by
  rw [← Category.assoc,D.lift_j,D.product.lift_proj]

theorem lift_over (t : space L ⟶ space k) (v : ι → (space L ⟶ X))
    (hv : ∀ i, v i ≫ p = t) (h : Function.Injective v) :
    D.lift t v hv h ≫ D.q ≫ s = t := by
  rw [D.over,← Category.assoc,D.lift_j,D.product.lift_over]

theorem ext {a b : T ⟶ D.U} (h : a ≫ D.j ≫ D.b = b ≫ D.j ≫ D.b)
    (e : ∀ i, a ≫ D.j ≫ D.π i = b ≫ D.j ≫ D.π i) : a = b := by
  apply (cancel_mono D.j).mp
  apply D.product.ext
  · rw [Category.assoc,Category.assoc,h]
  intro i
  rw [Category.assoc,Category.assoc,e]

def reindex (σ : Equiv.Perm ι) : D.P ⟶ D.P :=
  D.product.lift D.b (D.π ∘ σ) (fun _ => D.product.over _)

theorem reindex_eval (σ : Equiv.Perm ι) (i : ι) :
    D.reindex σ ≫ D.π i = D.π (σ i) := D.product.lift_proj ..

theorem reindex_over (σ : Equiv.Perm ι) : D.reindex σ ≫ D.b = D.b :=
  D.product.lift_over ..

theorem reindex_one : D.reindex 1 = 𝟙 D.P := by
  apply D.product.ext
  · rw [D.reindex_over,Category.id_comp]
  intro i
  rw [D.reindex_eval,Category.id_comp]
  rfl

theorem reindex_mul (σ τ : Equiv.Perm ι) :
    D.reindex (σ * τ) = D.reindex σ ≫ D.reindex τ := by
  apply D.product.ext
  · rw [Category.assoc,D.reindex_over,D.reindex_over,D.reindex_over]
  intro i
  rw [Category.assoc,D.reindex_eval,D.reindex_eval,D.reindex_eval]
  rfl

instance reindex_iso (σ : Equiv.Perm ι) : IsIso (D.reindex σ) :=
  ⟨D.reindex σ⁻¹,by rw [← D.reindex_mul,mul_inv_cancel,D.reindex_one],
    by rw [← D.reindex_mul,inv_mul_cancel,D.reindex_one]⟩

theorem reindex_range (σ : Equiv.Perm ι) :
    Set.range (D.j ≫ D.reindex σ) ⊆ Set.range D.j := by
  rintro _ ⟨x,rfl⟩
  let t := D.U.fromSpecResidueField x
  have h := (D.distinct _ (t ≫ D.j ≫ D.reindex σ)).mpr (by
    simp only [Category.assoc,D.reindex_eval]
    exact (D.injective t).comp σ.injective)
  exact h ⟨IsLocalRing.closedPoint (D.U.residueField x),by
    unfold t
    exact congrArg (D.j ≫ D.reindex σ) (D.U.fromSpecResidueField_apply x _)⟩

def action (σ : Equiv.Perm ι) : D.U ⟶ D.U :=
  IsOpenImmersion.lift D.j _ (D.reindex_range σ)

theorem action_j (σ : Equiv.Perm ι) : D.action σ ≫ D.j = D.j ≫ D.reindex σ :=
  IsOpenImmersion.lift_fac ..

theorem action_eval (σ : Equiv.Perm ι) (i : ι) :
    D.action σ ≫ D.j ≫ D.π i = D.j ≫ D.π (σ i) := by
  rw [← Category.assoc,D.action_j,Category.assoc,D.reindex_eval]

theorem action_one : D.action 1 = 𝟙 D.U := by
  apply (cancel_mono D.j).mp
  rw [D.action_j,D.reindex_one,Category.comp_id,Category.id_comp]

theorem action_mul (σ τ : Equiv.Perm ι) : D.action (σ * τ) = D.action σ ≫ D.action τ := by
  apply (cancel_mono D.j).mp
  rw [Category.assoc,D.action_j,D.action_j,D.reindex_mul,
    ← Category.assoc,← Category.assoc,D.action_j]

theorem action_q [IsReduced D.U] [IsSeparated s] (σ : Equiv.Perm ι) :
    D.action σ ≫ D.q = D.q := by
  apply ext_of_fromSpecResidueField_eq _ _ s Set.univ dense_univ
  · intro x _
    rw [← Category.assoc,eq_comm]
    exact (D.fibre _ _).mpr ⟨σ,fun i => by rw [Category.assoc,D.action_eval]⟩
  rw [Category.assoc,D.over,← Category.assoc,D.action_j,Category.assoc,D.reindex_over]

theorem free {x : space L ⟶ D.U} {σ τ : Equiv.Perm ι}
    (h : x ≫ D.action σ = x ≫ D.action τ) : σ = τ := by
  ext i
  apply D.injective x
  dsimp only
  rw [← D.action_eval,← D.action_eval τ,← Category.assoc,h,Category.assoc]

theorem transitive (x y : space L ⟶ D.U) (h : x ≫ D.q = y ≫ D.q) :
    ∃ σ : Equiv.Perm ι, x ≫ D.action σ = y := by
  obtain ⟨σ,hσ⟩ := (D.fibre x y).mp h
  refine ⟨σ,D.ext ?_ (fun i => ?_)⟩
  · rw [Category.assoc,← Category.assoc (D.action σ),D.action_j,
      Category.assoc,D.reindex_over,← D.over,← Category.assoc,h,Category.assoc]
  rw [Category.assoc,D.action_eval,hσ]

end Ordered
end
end ConjectureE.Symmetric
