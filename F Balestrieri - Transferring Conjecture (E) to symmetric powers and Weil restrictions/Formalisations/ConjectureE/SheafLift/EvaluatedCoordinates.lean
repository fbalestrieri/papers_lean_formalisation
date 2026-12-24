import ConjectureE.SheafLift.PairChart

/-! # The transition unit evaluated in normalised coordinates -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Projective
open ProjectiveSpace ConjectureEGeometry.AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

open Divisor
variable {V W : (P k d).Etale} {A : Type} [CommRing A]

abbrev constUnit (V : (P k d).Etale) : kˣ →* Γ(V.left,⊤)ˣ :=
  onUnits (scalar (V.hom ≫ projectiveStructure k d))

theorem const_res (j : W ⟶ V) (x : kˣ) :
    unitsOf j.left (constUnit V x) = constUnit W x := by
  let p := projectiveStructure k d
  have he : j.left ≫ V.hom ≫ p = W.hom ≫ p := by
    rw [← Category.assoc,MorphismProperty.Over.w]
  have e : scalar (W.hom ≫ p) = j.left.appTop.hom.comp (scalar (V.hom ≫ p)) := by
    unfold scalar
    rw [← he,Scheme.Hom.comp_appTop,← Category.assoc]
    rfl
  change _ = onUnits (scalar (W.hom ≫ p)) x
  rw [e]
  rfl

theorem eval_const (p : space A ⟶ V.left) (c : k →+* A)
    (h : (p ≫ V.hom) ≫ projectiveStructure k d = spec c) (x : kˣ) :
    unitValue p (constUnit V x) = onUnits c x := by
  apply Units.ext
  change evalAt p ((KummerChart.coord (V.hom ≫ projectiveStructure k d)).hom x.val) = c x.val
  erw [eval_coord (A := .of A) (B := .of k),← Category.assoc,h,spec,Spec.preimage_map]
  rfl

theorem eval_trans (a b : Tag V) (p : space A ⟶ V.left) {c : k →+* A}
    {v : Fin (d+1) → A} {hi : v a.1 = 1} (h : p ≫ V.hom = affinePoint c v a.1 hi) :
    (unitValue p (transUnit a b)).val = v b.1 := by
  have e := evaluated p (arrow a)
  rw [Category.assoc,over_chart,h] at e
  exact congrFun (affinePoint_injective e.symm) b.1

variable (k : Type) [Field k] {i : Fin (d+1)} (j : Other i)
abbrev pairScalar : k →+* localRing k j :=
  (algebraMap (MvPolynomial (Other i) k) (localRing k j)).comp MvPolynomial.C

theorem pair_formula :
    pairMap k j = affinePoint (pairScalar k j)
      ((algebraMap (MvPolynomial (Other i) k) (localRing k j)) ∘ insertOne i MvPolynomial.X) i (by simp) := by
  exact affinePoint_natural (MvPolynomial.C (σ := Other i) (R := k)) (insertOne i MvPolynomial.X) i (insertOne_self ..) (algebraMap _ _)

theorem pair_variable :
    (unitValue (𝟙 (space (localRing k j))) (transUnit (V := pairTest k j)
      ⟨i,pairLeft k j⟩ ⟨j.val,pairRight k j⟩)).val =
        algebraMap (MvPolynomial (Other i) k) (localRing k j) (MvPolynomial.X j) := by
  have e : 𝟙 (space (localRing k j)) ≫ (pairTest k j).hom =
      affinePoint (pairScalar k j) ((algebraMap (MvPolynomial (Other i) k) (localRing k j)) ∘ insertOne i MvPolynomial.X)
        i (by simp) := (Category.id_comp _).trans (pair_formula k j)
  exact (eval_trans (V := pairTest k j) ⟨i,pairLeft k j⟩ ⟨j.val,pairRight k j⟩ _ e).trans
    (congrArg (algebraMap (MvPolynomial (Other i) k) (localRing k j)) (insertOne_other i MvPolynomial.X j))

end
end ConjectureE.SheafLift.Projective
