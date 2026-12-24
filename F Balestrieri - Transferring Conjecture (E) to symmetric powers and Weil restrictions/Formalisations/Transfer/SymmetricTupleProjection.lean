import ConjectureE.BrauerGeometry.TraceTupleDescent

/-! # Descent of maps on ordered tuples with distinct images -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k : Type} [Field k]
open Symmetric
variable {U V W : Scheme.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : X ⟶ space k} {r : Y ⟶ space k} {s : U ⟶ space k} {t : V ⟶ space k}

variable (D : Symmetric.Ordered p s ι) (E : Symmetric.Ordered r t ι) (v : X ⟶ Y)

/-- A map on ordered tuples that respects every coordinate descends
through the finite étale cover forgetting the order. -/
theorem descend_tuples [CharZero k] [IsSeparated t]
    (A : W ⟶ space k) [Smooth A] (q : S ⟶ W) [IsFinite q] [Etale q] [Surjective q]
    (u : S ⟶ D.U) (h : W ⟶ U) (hu : u ≫ D.q = q ≫ h) (ha : h ≫ s = A)
    (a : S ⟶ E.U) (hb : a ≫ E.j ≫ E.b = u ≫ D.j ≫ D.b)
    (he : ∀ i, a ≫ E.j ≫ E.π i = u ≫ D.j ≫ D.π i ≫ v) :
    ∃ f : W ⟶ V, q ≫ f = a ≫ E.q ∧ f ≫ t = A := by
  apply descend_on_fields A t q (a ≫ E.q)
  · rw [Category.assoc,E.over,hb,← D.over,← Category.assoc,hu,Category.assoc,ha]
  intro L _ b c e
  have he' : (b ≫ u) ≫ D.q = (c ≫ u) ≫ D.q := by
    rw [Category.assoc,Category.assoc,hu,← Category.assoc,e,Category.assoc]
  obtain ⟨σ,hσ⟩ := (D.fibre _ _).mp he'
  rw [← Category.assoc,← Category.assoc]
  apply (E.fibre _ _).mpr
  refine ⟨σ,fun i => ?_⟩
  rw [Category.assoc,Category.assoc,he,he]
  simpa only [Category.assoc] using congrArg (· ≫ v) (hσ i)

namespace Tuple
variable (hv : v ≫ r = p)

def project (hv : v ≫ r = p) : D.U ⟶ E.P :=
  E.product.lift (D.j ≫ D.b) (fun i => D.j ≫ D.π i ≫ v) (fun i =>
    by rw [Category.assoc,Category.assoc,hv,D.product.over])

theorem project_over : project D E v hv ≫ E.b = D.j ≫ D.b :=
  E.product.lift_over ..

theorem project_eval (i : ι) : project D E v hv ≫ E.π i = D.j ≫ D.π i ≫ v :=
  E.product.lift_proj ..

def Preserves (u : S ⟶ D.U) : Prop :=
  ∀ (L : Type) [Field L] (a : space L ⟶ S),
    Function.Injective (fun i => a ≫ u ≫ D.j ≫ D.π i ≫ v)

theorem preserves_iff (u : S ⟶ D.U) :
    Preserves D v u ↔ Set.range (u ≫ project D E v hv) ⊆ Set.range E.j := by
  constructor
  · intro h
    rintro _ ⟨x,rfl⟩
    let a := S.fromSpecResidueField x
    have H := (E.distinct (S.residueField x) (a ≫ u ≫ project D E v hv)).mpr (by
      simpa only [Category.assoc,project_eval] using h _ a)
    have H' := H (Set.mem_range_self (IsLocalRing.closedPoint (S.residueField x)))
    have ha : a (IsLocalRing.closedPoint (S.residueField x)) = x :=
      Scheme.fromSpecResidueField_apply _ _
    change (u ≫ project D E v hv) (a (IsLocalRing.closedPoint (S.residueField x))) ∈ _ at H'
    rw [ha] at H'
    exact H'
  intro h L _ a
  simpa only [Category.assoc,project_eval] using
    (E.distinct L (a ≫ u ≫ project D E v hv)).mp
      (show Set.range _ ⊆ Set.range E.j from by rintro _ ⟨x,rfl⟩; exact h ⟨a x,rfl⟩)

/-- Unordered configurations whose entries remain distinct under v. -/
def good : U.Opens :=
  ⟨(D.q '' ((project D E v hv) ⁻¹' Set.range E.j)ᶜ)ᶜ,
    (D.q.isClosedMap _ (E.j.isOpenEmbedding.isOpen_range.preimage
      (project D E v hv).continuous).isClosed_compl).isOpen_compl⟩

theorem good_preserves (u : S ⟶ D.U)
    (h : Set.range (u ≫ D.q) ⊆ good D E v hv) :
    Preserves D v u := by
  apply (preserves_iff D E v hv u).mpr
  rintro _ ⟨x,rfl⟩
  by_contra hn
  exact h (Set.mem_range_self x) ⟨u x,hn,rfl⟩

theorem preserves_good (u : S ⟶ D.U) (h : Preserves D v u) :
    Set.range (u ≫ D.q) ⊆ good D E v hv := by
  rintro _ ⟨x,rfl⟩ ⟨y,hy,e⟩
  let a := pullback.fst (u ≫ D.q) D.q
  let b := pullback.snd (u ≫ D.q) D.q
  obtain ⟨z,hz,hz'⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback (u ≫ D.q) D.q) x y e.symm
  have H : Preserves D v b := by
    intro L _ w
    have hq : (w ≫ a ≫ u) ≫ D.q = (w ≫ b) ≫ D.q := by
      rw [Category.assoc,Category.assoc,Category.assoc,pullback.condition]
    obtain ⟨σ,hσ⟩ := (D.fibre _ _).mp hq
    intro i j hij
    apply σ.injective
    apply h L (w ≫ a)
    have h₁ := congrArg (· ≫ v) (hσ i)
    have h₂ := congrArg (· ≫ v) (hσ j)
    simp only [Category.assoc] at h₁ h₂ ⊢
    exact h₁.symm.trans (hij.trans h₂)
  apply hy
  rw [← hz']
  exact (preserves_iff D E v hv b).mp H ⟨z,rfl⟩

end Tuple

end
end ConjectureE.BrauerGeometry.Trace
