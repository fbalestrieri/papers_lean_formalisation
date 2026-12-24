import ConjectureE.Ultra.PencilSection
import ConjectureE.Ultra.UltraIteration
import Mathlib.RingTheory.Henselian

/-! # Realising generic pencil parameters over another ultraproduct -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Pencil
variable (F : Type) [Field F] [Infinite F]

def generic : Ultrafilter (F × F) :=
  along (Ultrafilter.of cofinite) (Ultrafilter.of cofinite)

theorem avoid_polynomial {p : F[X]} (hp : p ≠ 0) :
    ∀ᶠ a : F in (Ultrafilter.of (cofinite : Filter F)), p.eval a ≠ 0 := by
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  rw [eventually_cofinite]
  simpa only [not_not,IsRoot.def] using finite_setOf_isRoot hp

def parametersAt : F[X][X] →+* Product (generic F) (fun _ => F) :=
  assemble (generic F) (fun t => (atPair F t.2 t.1).toRingHom)

theorem parametersAt_injective : Function.Injective (parametersAt F) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  by_contra hn
  apply (show parametersAt F p ≠ 0 from ?_) hp
  rw [parametersAt,assemble_apply,nonzero_iff,generic,along_iff]
  filter_upwards [avoid_polynomial F (leadingCoeff_ne_zero.mpr hn)] with a ha
  have he : p.map (evalRingHom a) ≠ 0 := by
    intro hz
    apply ha
    change evalRingHom a (p.coeff p.natDegree) = _
    rw [← coeff_map,hz,coeff_zero]
  have h : (aeval a : F[X] →ₐ[F] F).toRingHom = evalRingHom a :=
    RingHom.ext fun t => congrFun (coe_aeval_eq_eval a) t
  filter_upwards [avoid_polynomial F he] with b hb
  change eval₂ (aeval a : F[X] →ₐ[F] F).toRingHom b p ≠ 0
  rw [h,← eval_map]
  exact hb

def genericField : Params F →+* Product (generic F) (fun _ => F) :=
  IsFractionRing.lift (parametersAt_injective F)

theorem generic_const (a : F) :
    genericField F (algebraMap F (Params F) a) = diagonal (generic F) F a := by
  rw [IsScalarTower.algebraMap_apply F F[X][X] (Params F),genericField,
    IsFractionRing.lift_algebraMap,parametersAt,diagonal,assemble_apply,assemble_apply]
  exact congrArg (mk _ _) (funext fun t => (atPair F t.2 t.1).commutes a)

/-- The extension realising the two generic parameters is again an
ultraproduct of finite fields. Affine tests over the old field descend. -/
theorem extension {ι : Type} (U : Ultrafilter ι) (k : ι → Type)
    [∀ i, Field (k i)] [∀ i, Finite (k i)] [CharZero (Product U k)] :
    ∃ (J : Type) (V : Ultrafilter J) (G : J → Type) (_ : ∀ i, Field (G i))
      (_ : ∀ i, Finite (G i)) (_ : CharZero (Product V G))
      (s : Params (Product U k) →+* Product V G),
      Specializes (s.comp (algebraMap (Product U k) (Params (Product U k)))) := by
  let K := Product U k
  haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let V := generic K
  let G := fun t : (K × K) × ι => k t.2
  let e := iterated V U k
  let s := e.symm.toRingHom.comp (genericField K)
  let c := s.comp (algebraMap K (Params K))
  letI : Algebra K (Product (along V U) G) := c.toAlgebra
  haveI : CharZero (Product (along V U) G) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  refine ⟨_,along V U,G,inferInstance,inferInstance,inferInstance,s,?_⟩
  intro A _ _ _ x hx w hw
  refine diagonal_specializes V K (e.toRingHom.comp x) ?_ w
    (fun h => hw (e.injective (h.trans (map_zero e).symm)))
  rw [RingHom.comp_assoc,hx]
  apply RingHom.ext
  intro a
  change e (e.symm (genericField K (algebraMap K (Params K) a))) = _
  rw [e.apply_symm_apply,generic_const]

end Pencil
end
end ConjectureE.Ultra
