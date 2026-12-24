import ConjectureEGeometry.ChowSingularNorm
import ConjectureEGeometry.ChowNormalizedCurve
import ConjectureEGeometry.ChowStalkNormalization

/-! # Norm and length on the actual local ring of a curve

At a point of a characteristic-zero curve of finite type, canonical integral
closures supply both normal models.  The identity therefore takes only the
finite algebra, its fraction field, and the actual curve stalk as input.
-/
open AlgebraicGeometry CategoryTheory
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
universe u v w z
variable (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
variable (K : Type v) [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
variable (B : Type w) [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
variable (L : Type z) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A B L]
  [Algebra K L] [IsScalarTower A K L] [FiniteDimensional K L]

/-- The order of the field norm of b equals the A-length of B/b, for an
arbitrary finite domain algebra B, given finite normalization of A. -/
theorem norm_length_of_finite_normalization [Module.Finite A (integralClosure A K)]
    (b : B) (hb : b ≠ 0) :
    WithZero.log (Ring.ordFrac A (Algebra.norm K (algebraMap B L b))) = ((Module.length A (B ⧸ Ideal.span {b})).toNat : ℤ) := by
  let T := integralClosure A K
  haveI : IsFractionRing T K := integralClosure.isFractionRing_of_finite_extension K K
  haveI : IsDedekindDomain T := normalization_dedekind A K
  haveI : IsScalarTower T K L := IsScalarTower.subalgebra A K L (integralClosure A K)
  haveI : IsScalarTower A T L := IsScalarTower.subalgebra' A K L (integralClosure A K)
  let U := integralClosure T L
  haveI : Module.Finite T U := IsIntegralClosure.finite T K L U
  haveI : IsDedekindDomain U := integralClosure.isDedekindDomain T K L
  haveI : IsFractionRing U L := integralClosure.isFractionRing_of_finite_extension K L
  letI : Algebra A U := ((algebraMap T U).comp (algebraMap A T)).toAlgebra
  haveI : IsScalarTower A T U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite A U := Module.Finite.trans T U
  have lands (c : B) : algebraMap B L c ∈ integralClosure T L :=
    ((Algebra.IsIntegral.isIntegral (R := A) c).map (IsScalarTower.toAlgHom A B L)).tower_top
  let incl : B →+* U := (algebraMap B L).codRestrict (integralClosure T L).toSubring lands
  letI : Algebra B U := incl.toAlgebra
  haveI : IsScalarTower B U L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A B U := IsScalarTower.of_algebraMap_eq fun a =>
    Subtype.ext ((IsScalarTower.algebraMap_apply A K L a).symm.trans (IsScalarTower.algebraMap_apply A B L a))
  haveI : Module.Finite B U := Module.Finite.of_restrictScalars_finite A B U
  exact log_ordFrac_norm_eq_cokernel_length A T K B U L b hb

/-- Norm of an arbitrary fraction with the two lengths that compute its
order. The numerator and denominator may vanish on different branches. -/
theorem norm_order_of_div [Module.Finite A (integralClosure A K)] (a b : B) (ha : a ≠ 0) (hb : b ≠ 0) :
    WithZero.log (Ring.ordFrac A (Algebra.norm K (algebraMap B L a / algebraMap B L b))) =
      ((Module.length A (B ⧸ Ideal.span {a})).toNat : ℤ) - (Module.length A (B ⧸ Ideal.span {b})).toNat := by
  let n (c : B) := Algebra.norm K (algebraMap B L c)
  have nz (c : B) (hc : c ≠ 0) : n c ≠ 0 := Algebra.norm_ne_zero_iff.mpr (by
    simpa only [map_zero] using (IsFractionRing.injective B L).ne hc)
  have div : Algebra.norm K (algebraMap B L a / algebraMap B L b) = n a / n b := by
    apply (eq_div_iff (nz b hb)).mpr
    rw [show n b = Algebra.norm K (algebraMap B L b) from rfl, ← map_mul,div_mul_cancel₀ _
      (by simpa only [map_zero] using (IsFractionRing.injective B L).ne hb)]
  have reg (c : B) (hc : c ≠ 0) : Ring.ordFrac A (n c) ≠ 0 := (map_ne_zero (Ring.ordFrac A (K := K))).mpr (nz c hc)
  rw [div,map_div₀, WithZero.log_div (reg a ha) (reg b hb)]
  exact congrArg₂ Sub.sub (norm_length_of_finite_normalization A K B L a ha) (norm_length_of_finite_normalization A K B L b hb)

/-- Application to the actual curve stalk. Local finite type over a
characteristic-zero field supplies finite normalization; hence the formula
requires no choice of normal model and no normality hypothesis. -/
theorem curve_order_norm_of_div {k : Type u} [Field k] [CharZero k] (C : PrincipalOrders.Curve.{u})
    (p : C.scheme ⟶ Spec (.of k)) [LocallyOfFiniteType p] (x : C.scheme)
    (S : Type v) [CommRing S] [IsDomain S] [Algebra (C.scheme.presheaf.stalk x) S]
    [Module.Finite (C.scheme.presheaf.stalk x) S]
    (F : Type w) [Field F] [Algebra S F] [IsFractionRing S F] [Algebra C.scheme.functionField F]
    [Algebra (C.scheme.presheaf.stalk x) F] [IsScalarTower (C.scheme.presheaf.stalk x) S F]
    [IsScalarTower (C.scheme.presheaf.stalk x) C.scheme.functionField F] [FiniteDimensional C.scheme.functionField F]
    (f : Fˣ) (a b : S) (ha : a ≠ 0) (hb : b ≠ 0) (rep : f.val = algebraMap S F a / algebraMap S F b) :
    PrincipalOrders.order C x (Units.map (Algebra.norm C.scheme.functionField) f) =
      ((Module.length (C.scheme.presheaf.stalk x) (S ⧸ Ideal.span {a})).toNat : ℤ) -
      (Module.length (C.scheme.presheaf.stalk x) (S ⧸ Ideal.span {b})).toNat := by
  let j := genericPoint C.scheme
  let σ : k →+* C.scheme.functionField := (p.stalkMap j).hom.comp (StructureSheaf.toStalk k (p j)).hom
  haveI : CharZero C.scheme.functionField := charZero_of_injective_ringHom σ.injective
  haveI := curve_normalization_finite C p x
  change WithZero.log (Ring.ordFrac _ (Algebra.norm C.scheme.functionField f.val)) = _
  rw [rep]
  exact norm_order_of_div _ C.scheme.functionField S F a b ha hb

end
end ConjectureEGeometry.ChowFiniteOrder
