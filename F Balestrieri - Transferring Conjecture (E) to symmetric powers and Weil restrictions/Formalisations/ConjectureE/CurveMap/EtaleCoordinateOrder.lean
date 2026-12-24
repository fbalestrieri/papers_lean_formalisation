import ConjectureE.CurveMap.NormalCurveCompletion

/-! # Orders of horizontal differences on étale curves -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ConjectureEGeometry.PrincipalOrders
open scoped Polynomial nonZeroDivisors
namespace ConjectureE.CurveMap
open Family ZeroCycle PrincipalBaseChange Chow ChowPrincipalNorm ChowFiniteOrder
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {U Y : Scheme.{0}}

attribute [local instance] at_closed

theorem linear_order (t : k) :
    letI := stalkDimension (lineCurve k) (atMap t (specPoint k).val)
    WithZero.log (Ring.ordFrac ((line k).presheaf.stalk (atMap t (specPoint k).val))
      (algebraMap k[X] (line k).functionField (Polynomial.X - Polynomial.C t))) = 1 := by
  letI := stalkDimension (lineCurve k) (atMap t (specPoint k).val)
  let a := Polynomial.X - Polynomial.C t
  have ha : a ≠ 0 := Polynomial.X_sub_C_ne_zero t
  let φ := algebraMap k[X] (FractionRing k[X])
  have inj := IsFractionRing.injective k[X] (FractionRing k[X])
  let r := Units.mk0 (φ a) (by simpa only [map_zero] using inj.ne ha)
  let u := Units.map (specField k[X]).toMonoidHom r
  have hu : u.val = algebraMap k[X] (line k).functionField a := (specField k[X]).commutes a
  have hd : principalDivisor (lineCurve k) u = atCycle t := by
    refine (realize_principal_eq_divisor k[X] (PrincipalDegree.polynomialDimension k) r).symm.trans ?_
    have he : factorCycle k[X] 1 = 0 := by
      rw [factorCycle, UniqueFactorizationMonoid.normalizedFactors_of_isUnit isUnit_one,
        Multiset.map_zero, Multiset.sum_zero]
    rw [principal_of_div k[X] a 1 ha one_ne_zero (by rw [map_one,div_one]; rfl),
      Ideal.span_singleton_one,← Ideal.one_eq_top,he,sub_zero]
    exact realize_linear_factor t
  let z := ZeroCycles.imagePoint (atMap t) (specPoint k)
  rw [← hu]
  change order (lineCurve k) z.val u = 1
  rw [← principalDivisor_coeff (lineCurve k) u z,hd,atCycle]
  change (FreeAbelianGroup.equivFinsupp _) ((ZeroCycles.pushforward (atMap t))
    (ZeroCycles.point (specPoint k))) z = 1
  rw [ZeroCycles.pushforward_point,
    ZeroCycles.Localization.multiplicity_closedImmersion,one_smul]
  change FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of z) z = 1
  rw [FreeAbelianGroup.toFinsupp_of,Finsupp.single_eq_same]

theorem etale_ord {C D : Curve.{0}} (f : C.scheme ⟶ D.scheme)
    [Etale f] [IsDominant f] (x : C.scheme) (z : D.scheme.functionField) :
    Ring.ordFrac (C.scheme.presheaf.stalk x) (pull f z) =
      Ring.ordFrac (D.scheme.presheaf.stalk (f x)) z := by
  let R := D.scheme.presheaf.stalk (f x)
  let S := C.scheme.presheaf.stalk x
  letI : Algebra R S := (f.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  haveI : Module.Flat R S := Flat.stalkMap f x
  haveI : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap f x
  haveI : Algebra.FormallyUnramified R S := FormallyUnramified.stalkMap f x
  exact ordFrac_map_of_maximalIdeal (pull f) (pull_stalk f x)
    (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)) z

variable {C D : Curve.{0}} (j : C.scheme ⟶ D.scheme) [IsOpenImmersion j]
    (w : Spec D.scheme.functionField ⟶ C.scheme) (hw : w ≫ j = genericMorphism D.scheme)
    (q : C.scheme ⟶ line k) [Etale q]

include hw in
omit [Etale q] in
theorem generic_polynomial [IsDominant j] [IsDominant q] (p : k[X]) :
    pull j ((Spec.preimage (w ≫ q)).hom p) =
      pull q (algebraMap k[X] (line k).functionField p) := by
  have e : Spec.map (CommRingCat.ofHom (pull j)) ≫ w = genericMorphism C.scheme := by
    apply (cancel_mono j).mp
    rw [Category.assoc,hw,pull_spec]
  have h := congrArg (fun m => Spec.preimage (m ≫ q)) e
  dsimp only at h
  rw [Category.assoc,Spec.preimage_comp,Spec.preimage_map,← pull_spec,Spec.preimage_comp,
    Spec.preimage_map,genericMorphism,Spec.fromSpecStalk_eq',Spec.preimage_map] at h
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) p

include hw in
theorem order_difference (x : C.scheme) (t : k) (hx : q x = atMap t (specPoint k).val) :
    WithZero.log (Ring.ordFrac (D.scheme.presheaf.stalk (j x))
      ((Spec.preimage (w ≫ q)).hom (Polynomial.X - Polynomial.C t))) = 1 := by
  haveI := open_dominant j
  haveI : IsDominant q := ⟨q.isOpenMap.isOpen_range.dense (Set.range_nonempty q)⟩
  rw [← etale_ord (C := C) (D := D) j x,generic_polynomial j w hw q,
    etale_ord (C := C) (D := lineCurve k) q x,hx]
  exact linear_order t

include hw in
theorem generic_transcendental [Algebra k D.scheme.functionField]
    (hc : ∀ l : k, (Spec.preimage (w ≫ q)).hom (Polynomial.C l) =
      algebraMap k D.scheme.functionField l) :
    Transcendental k ((Spec.preimage (w ≫ q)).hom Polynomial.X) := by
  haveI := open_dominant j
  haveI : IsDominant q := ⟨q.isOpenMap.isOpen_range.dense (Set.range_nonempty q)⟩
  let e := (Spec.preimage (w ≫ q)).hom
  have he : (Polynomial.aeval (R := k) (e Polynomial.X)).toRingHom = e := by
    apply Polynomial.ringHom_ext
    · exact fun l => (Polynomial.aeval_C _ _).trans (hc l).symm
    exact Polynomial.aeval_X _
  apply transcendental_iff_injective.mpr
  intro u v huv
  change (Polynomial.aeval (R := k) (e Polynomial.X)).toRingHom u =
    (Polynomial.aeval (R := k) (e Polynomial.X)).toRingHom v at huv
  rw [he] at huv
  haveI : IsFractionRing k[X] (line k).functionField :=
    functionField_isFractionRing_of_affine (.of k[X])
  apply IsFractionRing.injective k[X] (line k).functionField
  apply (pull q).injective
  rw [← generic_polynomial j w hw q,← generic_polynomial j w hw q]
  exact congrArg (pull j) huv

end
end ConjectureE.CurveMap
