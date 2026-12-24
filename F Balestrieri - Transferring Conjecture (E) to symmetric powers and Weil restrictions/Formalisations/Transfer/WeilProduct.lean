import Transfer.WeilGeometric

/-! # The Weil transfer of cycles on the projective representing scheme -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ProjectiveWeil ConjectureEGeometry.WeilEvaluation
open ConjectureEGeometry.ZeroCycles
open ConjectureE.Weil
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 85000
attribute [local instance] MvPolynomial.gradedAlgebra

def retag {T V S : Scheme.{0}} {u v : T ⟶ S} (e : u = v) (q : V ⟶ S) :
    OverHom u q ≃ OverHom v q where
  toFun x := ⟨x.val,x.property.trans e⟩
  invFun x := ⟨x.val,x.property.trans e.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {k K Ω : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
  [Module.Finite k K] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

local notation "W" => structureMap b p (i := j)
local notation "ε" => evaluation b p (i := j)
local notation "E" => (splitEmbeddings (k := k) (K := K) (Ω := Ω))
local notation "t" => (𝟙 (Spec (CommRingCat.of Ω)))
local notation "s" => (t ≫ ConjectureEGeometry.WeilAffine.scalarMap (k := k) Ω)

/-- Projective representability and the split tensor algebra give the
geometric points indexed by all embeddings of K. -/
def tuple : Points W Ω ≃ ∀ a : K →ₐ[k] Ω, OverHom (fieldMap a) p :=
  (retag (Category.id_comp _).symm W).trans <|
    (pointsEquiv b p s).trans <|
      (componentPoints E p t).trans <|
        Equiv.piCongrRight fun a => retag ((Category.id_comp _).trans (rho_eq a)) p

def insert (x : Points W Ω) (a : K →ₐ[k] Ω) :
    Spec (.of Ω) ⟶ scalarExtension K W :=
  pullback.lift x.val (fieldMap a) (by rw [x.property,fieldMap_over]; rfl)

theorem tuple_apply (x : Points W Ω) (a : K →ₐ[k] Ω) :
    (tuple b p j x a).val = insert b p j x a ≫ ε := by
  let h : x.val ≫ W = s := x.property.trans (Category.id_comp _).symm
  change component E t a ≫ relativeMap K W x.val h ≫ ε = _
  rw [← Category.assoc]
  apply congrArg (· ≫ ε)
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ extensionProjection K W = _
    rw [Category.assoc,relativeMap_projection,component_projection_assoc]
    exact (pullback.lift_fst ..).symm
  · change (_ ≫ _) ≫ extensionStructure K W = _
    rw [Category.assoc,relativeMap_structure,component_structure,Category.id_comp,rho_eq]
    exact (pullback.lift_snd ..).symm

def perm (g : Gal(Ω/k)) : Equiv.Perm (K →ₐ[k] Ω) where
  toFun a := g.toAlgHom.comp a
  invFun a := g.symm.toAlgHom.comp a
  left_inv a := AlgHom.ext fun x => g.symm_apply_apply (a x)
  right_inv a := AlgHom.ext fun x => g.apply_symm_apply (a x)

theorem tuple_conjugate (x y : Points W Ω) (g : Gal(Ω/k))
    (h : fieldMap g.toAlgHom ≫ x.val = y.val) (a : K →ₐ[k] Ω) :
    fieldMap g.toAlgHom ≫ (tuple b p j x a).val =
      (tuple b p j y (perm g a)).val := by
  rw [tuple_apply,tuple_apply,← Category.assoc]
  apply congrArg (· ≫ ε)
  unfold insert
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,pullback.lift_fst,h]
  · rw [Category.assoc,pullback.lift_snd,pullback.lift_snd]
    exact fieldMap_conjugate a _ g rfl

variable [IsAlgClosure k Ω] [IsProper p]

def geometricFactor (a : K →ₐ[k] Ω) : GeometricPoints p (OverHom (fieldMap a) p) := by
  letI : Algebra K Ω := a.toRingHom.toAlgebra
  haveI : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' a.comp_algebraMap.symm
  haveI : IsAlgClosure K Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) K⟩
  exact geometric p Ω

/-- The projective Weil restriction has the required geometric point data. -/
def projective : Splitting p W (fun a : K →ₐ[k] Ω => OverHom (fieldMap a) p) (Points W Ω) where
  source := geometricFactor p
  target := geometric W Ω
  split := tuple b p j
  permute x y h := by
    obtain ⟨g,hg⟩ := conjugate W x y h
    refine ⟨perm g,fun a => Subtype.ext ?_⟩
    change (tuple b p j x a).val (IsLocalRing.closedPoint Ω) =
      (tuple b p j y (perm g a)).val (IsLocalRing.closedPoint Ω)
    rw [← tuple_conjugate b p j x y g hg a]
    exact congrArg (tuple b p j x a).val (Subsingleton.elim _ _)

/-- The transfer on integral zero-cycles for the representing scheme. -/
def transfer (z : ZeroCycle X) : ZeroCycle (gluedScheme b p (i := j)) :=
  (projective (Ω := AlgebraicClosure k) b p j).cycle z

/-- Lemma 4.1(ii) on zero-cycles. -/
theorem degree_transfer (z : ZeroCycle X) :
    ZeroCycle.degree W (transfer b p j z) = ZeroCycle.degree p z ^ Module.finrank k K := by
  rw [transfer,Splitting.degree_cycle,AlgHom.card]

/-- Lemma 4.1(iii) on zero-cycles. -/
theorem transfer_congr (z w : ZeroCycle X) (n : ℕ) :
    ∃ c, transfer b p j (z + n • w) - transfer b p j z = n • c :=
  (projective (Ω := AlgebraicClosure k) b p j).cycle_congr z w n

end ConjectureE.Transfer.Weil
