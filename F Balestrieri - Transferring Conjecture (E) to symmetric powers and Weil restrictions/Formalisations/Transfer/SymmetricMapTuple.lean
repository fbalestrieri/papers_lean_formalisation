import Transfer.SymmetricMapSplit

/-! # Constructing the quotient-valued map over a splitting field -/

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

variable [Algebra k L] {p : X ⟶ space k} {s : Y ⟶ space L} {σ : Type}

/-- A morphism over k from the constant degree-m étale family
Y ×_L Spec K to X. -/
structure Family (p : X ⟶ space k) (s : Y ⟶ space L) (K : Type) [Field K] [Algebra L K] where
  eval : extended K s ⟶ X
  comm : eval ≫ p = ZeroCycle.projection K s ≫ s ≫ toBase k L

namespace Family
variable (D : Family p s K)

/-- Evaluation on one geometric sheet. -/
def sheet (x : T ⟶ Y) (u : T ⟶ space F) (h : x ≫ s = u ≫ toBase L F)
    (a : K →ₐ[L] F) : T ⟶ X :=
  pullback.lift x (u ≫ Spec.map (CommRingCat.ofHom a.toRingHom))
    (by rw [Category.assoc,arrows,h]) ≫ D.eval

omit [CharZero k] [CharZero L] [Module.Finite L K] in
theorem sheet_over (x : T ⟶ Y) (u : T ⟶ space F) (h : x ≫ s = u ≫ toBase L F)
    (a : K →ₐ[L] F) : D.sheet x u h a ≫ p = x ≫ s ≫ toBase k L := by
  rw [sheet,Category.assoc,D.comm,← Category.assoc]
  exact congrArg (· ≫ s ≫ toBase k L) (pullback.lift_fst ..)

def value [Algebra L M] (x : space M ⟶ Y) (h : x ≫ s = toBase L M)
    (a : K →ₐ[L] M) : space M ⟶ X :=
  pullback.lift x (Spec.map (CommRingCat.ofHom a.toRingHom)) (h.trans (arrows a).symm) ≫ D.eval

variable (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion i]
local notation "ε" => (∅ : Set (Equiv.Perm (Fin m)))
local notation "G" => (Set.univ : Set (Equiv.Perm (Fin m)))
local notation "P" => globalQuotient p (i := i) ε
local notation "Q" => globalQuotient p (i := i) G
local notation "π" => ZeroCycle.projection F s
local notation "r" => structureMap F s

/-- All the embeddings of K give an ordered tuple over F. -/
def tuple (e : Fin m ≃ (K →ₐ[L] F)) : extended F s ⟶ P :=
  (ordered_product p (i := i)).lift (π ≫ s ≫ toBase k L)
    (fun j => D.sheet π r pullback.condition (e j))
    (fun j => D.sheet_over π r pullback.condition (e j))

/-- The tuple modulo all permutations. -/
def quotient (e : Fin m ≃ (K →ₐ[L] F)) : extended F s ⟶ Q :=
  D.tuple i e ≫ unordered p (Fin m)

omit [CharZero L] [Module.Finite L K] in
theorem quotient_over (e : Fin m ≃ (K →ₐ[L] F)) :
    D.quotient i e ≫ quotientStructure p (i := i) G = π ≫ s ≫ toBase k L := by
  rw [quotient,Category.assoc,unordered,forgetGlobal_over]
  exact (ordered_product p (i := i)).lift_over ..

omit [CharZero L] [Module.Finite L K] in
theorem coordinate [Algebra L M] (e : Fin m ≃ (K →ₐ[L] F))
    (x : space M ⟶ extended F s) (h : (x ≫ π) ≫ s = toBase L M)
    (a : F →ₐ[L] M) (ha : x ≫ r = Spec.map (CommRingCat.ofHom a.toRingHom)) (j : Fin m) :
    (x ≫ D.tuple i e) ≫ entry p j = D.value (x ≫ π) h (a.comp (e j)) := by
  rw [Category.assoc,tuple,BrauerGeometry.Ordered.Product.lift_proj,sheet,value,← Category.assoc]
  apply congrArg (· ≫ D.eval)
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,pullback.lift_fst]
  rw [Category.assoc,pullback.lift_snd,pullback.lift_snd,← Category.assoc,ha,← Spec.map_comp]
  rfl

end Family

end
end ConjectureE.Transfer.SymmetricMap
