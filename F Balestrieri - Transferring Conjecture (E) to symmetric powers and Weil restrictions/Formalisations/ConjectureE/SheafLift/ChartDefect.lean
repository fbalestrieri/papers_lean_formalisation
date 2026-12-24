import ConjectureE.SheafLift.ChartTorsor
import ConjectureE.Tsen.FactorSets

/-! # The obstruction over the function field of an étale chart -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal NormalOpen
open scoped TensorProduct nonZeroDivisors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra.Etale R A] [Algebra R B] [Algebra.Etale R B]

abbrev asUnit (x : Sec (gm R) (test R A)) := ((onUnits R A).symm x).toMul

theorem asUnit_unit (x : Aˣ) : asUnit (unit R A x) = x :=
  (onUnits R A).symm_apply_apply (Additive.ofMul x)

theorem asUnit_add (x y : Sec (gm R) (test R A)) : asUnit (x + y) = asUnit x * asUnit y :=
  map_add (onUnits R A).symm x y

theorem asUnit_res (f : A →ₐ[R] B) (x : Sec (gm R) (test R A)) :
    asUnit (res (gm R) (arrow f) x) = unitMap f (asUnit x) := by
  obtain ⟨u,rfl⟩ := (unit_bijective R A).surjective x
  rw [res_unit,asUnit_unit,asUnit_unit]

variable {F L M : Type} [Field F] [Algebra R F]
    [Field L] [Algebra R L] [Algebra F L] [IsScalarTower R F L]
    [Field M] [Algebra R M] [Algebra F M] [IsScalarTower R F M]
    {r s : R} [Algebra.Etale R (chart L r)] [Algebra.Etale R (chart M s)]
    {a : integers (space R) ⟶ two (gm R)}
    {c : Gal(L/F) → Gal(L/F) → Sec (gm R) (Test L r)}

abbrev fieldValue (x : Sec (gm R) (Test L r)) : Lˣ :=
  unitMap (chart L r).val (asUnit x)

theorem fieldValue_injective :
    Function.Injective (fieldValue (L := L) (r := r)) := by
  intro x y he
  have eq : asUnit x = asUnit y := Units.ext (Subtype.ext (congrArg Units.val he))
  exact (onUnits R _).symm.injective eq

theorem fieldValue_add (x y : Sec (gm R) (Test L r)) :
    fieldValue (x+y) = fieldValue x * fieldValue y := by
  rw [fieldValue,asUnit_add,map_mul]

theorem fieldValue_action (g : Gal(L/F)) (x : Sec (gm R) (Test L r)) :
    (fieldValue (res _ (onChart r g) x) : L) = g (fieldValue x) := by
  rw [fieldValue,onChart,asUnit_res]; rfl

theorem fieldValue_refine (φ : L →ₐ[F] M) (h : r ∣ s) (x : Sec (gm R) (Test L r)) :
    (fieldValue (res _ (arrow (refineMap φ h)) x) : M) = φ (fieldValue x) := by
  rw [fieldValue,asUnit_res]; rfl

theorem HasDefect.field (d : HasDefect (gm R) (onChart r) (value a (Test L r)) c) :
    Tsen.Cocycle (fun g h => fieldValue (c g h)) := by
  intro g h t
  have e := congrArg (fun x => (fieldValue x : L)) (d.cocycle onChart_mul g h t)
  dsimp only at e
  rw [fieldValue_add,fieldValue_add,Units.val_mul,Units.val_mul,fieldValue_action] at e
  exact e

variable [IsDomain R] [IsFractionRing R F] [FiniteDimensional F M] [IsGalois F M]

theorem HasDefect.descend_chart (d : HasDefect (gm R) (onChart r) (value a (Test L r)) c)
    {k : Type} [Field k] (p : space R ⟶ space k) [Smooth p]
    (m : A →ₐ[R] chart M s) (hm : Function.Surjective (PrimeSpectrum.comap m.toRingHom))
    (φ : L →ₐ[F] M) (h : r ∣ s) (ρ : fixes F m →* Gal(L/F))
    (comm : ∀ g x, φ (ρ g x) = g.val (φ x))
    (b : Gal(L/F) → Sec (gm R) (Test M s))
    (hb : ∀ g t : fixes F m,
      g.val (fieldValue (b (ρ t))) * (fieldValue (b (ρ g)) : M) =
        φ (fieldValue (c (ρ g) (ρ t))) * (fieldValue (b (ρ g * ρ t)) : M)) :
    Lifts (gm R) (value a (test R A)) := by
  let f := arrow (refineMap φ h)
  let u := fun g : fixes F m => onChart s g.val
  have he (g) : f ≫ onChart r (ρ g) = u g ≫ f := by
    unfold f u
    rw [onChart,onChart,arrow_comp,arrow_comp,act_comm φ h _ _ (comm g)]
  have l := d.restrict f ρ u he
  rw [res_value] at l
  apply (chart_torsor (F := F) p m hm).lift
  rw [res_value]
  apply l.kill (fun g => b (ρ g))
  intro g t
  apply sub_eq_iff_eq_add.mpr
  apply fieldValue_injective
  apply Units.ext
  change (fieldValue (b (ρ g) + res (gm R) (onChart s g.val) (b (ρ t))) : M) =
    (fieldValue (res (gm R) (arrow (refineMap φ h)) (c (ρ g) (ρ t)) + b (ρ (g*t))) : M)
  rw [fieldValue_add,fieldValue_add,Units.val_mul,Units.val_mul,fieldValue_action,
    fieldValue_refine,map_mul ρ,mul_comm]
  exact hb g t

end
end ConjectureE.SheafLift
