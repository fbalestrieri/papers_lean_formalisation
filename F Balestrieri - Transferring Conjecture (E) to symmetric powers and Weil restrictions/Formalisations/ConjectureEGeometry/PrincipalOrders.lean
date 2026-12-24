import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.OrderOfVanishing.Basic

/-! # Local coefficients of a principal zero-cycle

On an integral curve the coefficient at a point is the order in its
one-dimensional local ring. The length definition of order also applies
at singular points; normality of the curve is unnecessary.
-/
open AlgebraicGeometry
namespace ConjectureEGeometry.PrincipalOrders
universe u

structure Curve where
  scheme : Scheme.{u}
  [integral : IsIntegral scheme]
  [noetherian : IsNoetherian scheme]
  dimension : topologicalKrullDim scheme = 1

attribute [instance] Curve.integral Curve.noetherian

instance stalkDimension (C : Curve) (x : C.scheme) :
    Ring.KrullDimLE 1 (C.scheme.presheaf.stalk x) := by
  apply Ring.krullDimLE_iff.mpr
  rw [ringKrullDim_stalk_eq_coheight]
  have compare := Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := C.scheme))
  exact (Order.coheight_le_krullDim x).trans (compare.symm.trans C.dimension).le

noncomputable def order (C : Curve) (x : C.scheme) (f : C.scheme.functionFieldˣ) : ℤ :=
  WithZero.log (Ring.ordFrac (C.scheme.presheaf.stalk x) f.val)

theorem order_eq_zero_of_unit (C : Curve) (x : C.scheme) (f : C.scheme.functionFieldˣ)
    (u : (C.scheme.presheaf.stalk x)ˣ)
    (hu : algebraMap (C.scheme.presheaf.stalk x) C.scheme.functionField u.val = f.val) :
    order C x f = 0 := by
  let R := C.scheme.presheaf.stalk x
  rw [order, ← hu, Ring.ordFrac_eq_ord R u.ne_zero]
  rw [Ring.ordMonoidWithZeroHom_eq_coe R (mem_nonZeroDivisors_iff_ne_zero.mpr u.ne_zero)
    (n := 0) (by simp)]
  rfl

end ConjectureEGeometry.PrincipalOrders
