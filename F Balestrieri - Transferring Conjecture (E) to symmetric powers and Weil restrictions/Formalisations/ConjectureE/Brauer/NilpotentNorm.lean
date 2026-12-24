import ConjectureE.Brauer.TraceTransitivity

/-! # The norm of a finite local algebra with rational residue field

Over a reduced base, the norm of an element differing from a scalar by
a nilpotent is a power of that scalar. On affine tests this identifies
the norm of a thickened point with the appropriate power of restriction.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Brauer
noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

/-- Nilpotent perturbations of a scalar have the same determinant
over a reduced base. No integrality of the base is needed. -/
theorem norm_scalar_sub_nilpotent {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Module.Free R A] [_root_.IsReduced R]
    (x : A) (a : R) (h : IsNilpotent (algebraMap R A a - x)) :
    Algebra.norm R x = Algebra.norm R (algebraMap R A a) := by
  nontriviality R
  let f := Algebra.lmul R A (algebraMap R A a - x)
  have hn : IsNilpotent f := h.map (Algebra.lmul R A)
  have hc : IsNilpotent (LinearMap.charpoly f - Polynomial.X ^ Module.finrank R A) := by
    rw [Module.finrank_eq_card_chooseBasisIndex]
    apply Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
    exact hn.map (LinearMap.toMatrixAlgEquiv (Module.Free.chooseBasis R A))
  have hd := (hc.map (Polynomial.evalRingHom a)).eq_zero
  rw [map_sub, sub_eq_zero, Polynomial.coe_evalRingHom, LinearMap.eval_charpoly,
    Polynomial.eval_pow, Polynomial.eval_X] at hd
  have he : algebraMap R (Module.End R A) a - f = Algebra.lmul R A x := by
    unfold f
    rw [map_sub, AlgHom.commutes, sub_sub_cancel]
  rw [Algebra.norm_algebraMap, Algebra.norm_apply, ← hd, he]

/-- Pulling a function to zero by a surjective morphism of affines
detects nilpotence on the target. -/
theorem nilpotent_of_surjective {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [Surjective f] {a : Γ(Y,⊤)} (ha : f.appTop a = 0) : IsNilpotent a := by
  haveI : Surjective (X.isoSpec.hom ≫ Spec.map f.appTop) := by
    rw [Scheme.isoSpec_hom_naturality]
    infer_instance
  haveI := Surjective.of_comp X.isoSpec.hom (Spec.map f.appTop)
  exact mem_nilradical.mp
    ((PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f.appTop.hom).mp
      (Spec.map f.appTop).denseRange (show a ∈ RingHom.ker f.appTop.hom from ha))

/-- The sections of an affine étale test over a field form a reduced ring. -/
theorem reduced_test {K : Type u} [Field K] (U : (Spec (.of K)).Etale)
    (hu : IsAffine U.left) : _root_.IsReduced Γ(U.left,⊤) := by
  let A := Γ(U.left,⊤)
  let t : Spec A ⟶ Spec (.of K) := U.left.isoSpec.inv ≫ U.hom
  haveI : Etale t := inferInstanceAs (Etale (U.left.isoSpec.inv ≫ U.hom))
  letI : Algebra K A := (Spec.preimage t).hom.toAlgebra
  haveI : Algebra.Etale K A := by
    apply RingHom.etale_algebraMap.mp
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    change Etale (Spec.map (Spec.preimage t))
    rw [Spec.map_preimage]
    exact inferInstance
  exact Algebra.FormallyUnramified.isReduced_of_field K A

theorem component_cartesian {X Y Z : Scheme.{u}} (p : X ⟶ Y) (j : Z ⟶ X) (U : Y.Etale) :
    IsPullback (componentTestMap p j U) (pullback.snd U.hom (j ≫ p))
      (pullback.snd U.hom p) j := by
  apply IsPullback.of_right _ (componentTestMap_snd p j U)
    (IsPullback.of_hasPullback U.hom p)
  rw [componentTestMap_fst]
  exact IsPullback.of_hasPullback _ _

/-- On each affine chart with free direct image, a scalar agreeing with a
unit on a surjective test has the same norm. -/
theorem normSection_scalar {K : Type u} [Field K] {X V : Scheme.{u}} [IsAffine V]
    (p : X ⟶ Spec (.of K)) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    (U : (Spec (.of K)).Etale) (hU : freeChart p U)
    (e : V ⟶ pullback U.hom p) [Surjective e]
    (x : Γ(pullback U.hom p,⊤)ˣ) (a : Γ(U.left,⊤)ˣ)
    (he : e.appTop ((pullback.fst U.hom p).appTop a.val) = e.appTop x.val) :
    normSection p U x =
      normSection p U (Units.map (pullback.fst U.hom p).appTop.hom.toMonoidHom a) := by
  let t := pullback.fst U.hom p
  haveI : IsAffine ((𝟭 Scheme).obj U.left) := hU.1
  haveI : IsFinite t := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsAffine (pullback U.hom p) := isAffine_of_isAffineHom t
  let R := Γ((𝟭 Scheme).obj U.left,⊤)
  let B := Γ(pullback U.hom p,⊤)
  letI : Algebra R B := t.appTop.hom.toAlgebra
  haveI : Module.Free R B := hU.2.2
  haveI : Module.Finite R B := hU.2.1
  haveI : _root_.IsReduced R := reduced_test U hU.1
  rw [normSection_on_chart p U hU, normSection_on_chart p U hU]
  apply Units.ext
  apply norm_scalar_sub_nilpotent (R := R) (A := B) x.val a.val
  apply nilpotent_of_surjective e
  change e.appTop.hom (t.appTop a.val - x.val) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr he

end
end ConjectureE.Brauer
