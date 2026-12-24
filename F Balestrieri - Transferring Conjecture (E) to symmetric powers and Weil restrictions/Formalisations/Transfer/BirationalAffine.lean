import Transfer.BirationalPrincipalize

/-! # Simultaneous principalization of finitely many local ideals -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
open scoped Polynomial
namespace ConjectureE.Transfer.Birational
open GeometricModels.Modification ZeroCycle Family Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k K : Type} [Field k] [Field K]

open Scheme.IdealSheafData
open Scheme.BlowUpSequence

open TopologicalSpace

theorem ker_iso {A B C : CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ C) [IsIso g] :
    RingHom.ker (f ≫ g).hom = RingHom.ker f.hom := by
  ext x
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso g).1

/-- Take the scheme-theoretic closure of an affine ideal in the ambient scheme. -/
theorem affine_ideal [IsNoetherian X] (U : X.affineOpens) (I : Ideal Γ(X,U)) :
    ∃ J : X.IdealSheafData, J.ideal U = I := by
  let a : Γ(X,U) ⟶ CommRingCat.of (Γ(X,U) ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let f := Spec.map a ≫ U.property.fromSpec
  haveI : QuasiCompact f := by infer_instance
  refine ⟨f.ker,?_⟩
  rw [Scheme.Hom.ker_apply]
  dsimp only [f]
  rw [Scheme.Hom.comp_app,U.property.fromSpec_app_self, Category.assoc,
    (Spec.map a).naturality, ← Category.assoc]
  have he : (Scheme.ΓSpecIso Γ(X,U)).inv ≫ (Spec.map a).appTop =
      a ≫ (Scheme.ΓSpecIso _).inv := (Scheme.ΓSpecIso_inv_naturality a).symm
  rw [he,ker_iso,ker_iso]
  exact Ideal.mk_ker

/-- Simultaneous principalization via the product ideal. -/
theorem product_ideal {ι : Type} (I : ι → X.IdealSheafData) (x : X)
    (hx : ∀ i, x ∉ (I i).support) (s : Finset ι) :
    ∃ J : X.IdealSheafData, x ∉ J.support ∧
      ∀ {V : Scheme.{0}} (f : V ⟶ X), (J.comap f).IsInvertible →
        ∀ i ∈ s, ((I i).comap f).IsInvertible := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤,by rw [support_top]; exact id,fun _ _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert a s _ ih =>
    obtain ⟨J,hJ,h⟩ := ih
    refine ⟨I a * J,?_,?_⟩
    · rw [support_mul]
      exact fun ha => Or.elim ha (hx a) hJ
    intro V f hf i hi
    rw [comap_mul] at hf
    rcases Finset.mem_insert.mp hi with rfl|hs
    · exact hf.of_mul.1
    exact h f hf.of_mul.2 i hs

/-- Make any finite collection of ideals invertible at once. -/
theorem simultaneous [CharZero k] (p : X ⟶ space k) (hp : Variety p)
    {ι : Type} (I : ι → X.IdealSheafData) (x : X) (hx : ∀ i, x ∉ (I i).support)
    (s : Finset ι) : ∃ (V : Scheme.{0}) (f : V ⟶ X),
      Variety (f ≫ p) ∧ Universal f ∧ ∀ i ∈ s, ((I i).comap f).IsInvertible := by
  obtain ⟨J,hJ,h⟩ := product_ideal I x hx s
  obtain ⟨V,f,hp',hf,hi,-⟩ := principalize p hp J x hJ
  exact ⟨V,f,hp',hf,h f hi⟩

end
end ConjectureE.Transfer.Birational
