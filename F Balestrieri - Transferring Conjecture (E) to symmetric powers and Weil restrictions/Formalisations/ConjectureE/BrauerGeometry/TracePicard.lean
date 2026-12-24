import ConjectureE.BrauerGeometry.TraceKernel
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! # Hilbert 90 for arithmetic Picard classes on the ordered open -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open RootTrace
variable [CharZero k] (p : X ⟶ space k) {n : ℕ} [GeometricallyIntegral p]
  [IsSeparated p] [Smooth p]
local notation "G" => multiplicativeGroup

variable (L : Level k)

omit [GeometricallyIntegral p] [IsSeparated p] [Smooth p] [CharZero k] in
theorem conjugate_constant (g : Gal(L/k)) (u : Lˣ) :
    res (G X) (conjugate p g)
      (constantUnit (baseTest p L) (extensionStructure L p) (Additive.ofMul u)) =
    constantUnit (baseTest p L) (extensionStructure L p) (Additive.ofMul (g • u)) := by
  rw [constantUnit_apply,constantUnit_apply]
  refine (map_unitSection (conjugate p g) _).trans ?_
  apply congrArg (unitSection X (baseTest p L))
  apply Units.ext
  exact scalar_natural _ _ _ _ (conjugate_snd p g) u.val

theorem descent_picard (hz : FirstZeros p) (x : global (nextObj (G X)))
    (y : Sec (mid (G X)) (baseTest p L))
    (hy : atTest (proj (G X)) _ y = res _ (structureArrow p L) x) :
    ∃ b, atTest (proj (G X)) (Brauer.topTest X) b = x := by
  let U := baseTest p L
  let j := structureArrow p L
  let f := constantUnit U (extensionStructure L p)
  have hf : Function.Bijective f := by
    have H := units_level p hz L
    refine ⟨fun a b e => Additive.toMul.injective (H.1 ((sectionsUnits U).injective e)),?_⟩
    intro w
    obtain ⟨u,hu⟩ := H.2 ((sectionsUnits U).symm w).toMul
    refine ⟨Additive.ofMul u,?_⟩
    unfold f
    rw [constantUnit_apply,show (Additive.ofMul u).toMul = u from rfl]
    erw [hu]
    exact (sectionsUnits U).apply_symm_apply _
  let a := (atTest (Injective.ι (G X)) U).comp f
  have ha : Function.Injective a := (atTest_injective (Injective.ι (G X)) U).comp hf.1
  have he (g : Gal(L/k)) (u : Lˣ) :
      a (Additive.ofMul (g • u)) = res _ (conjugate p g) (a (Additive.ofMul u)) := by
    unfold a f
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,← natural,conjugate_constant]
  have h (g : Gal(L/k)) :
      ∃ u : Lˣ, a (Additive.ofMul u) = res _ (conjugate p g) y - y := by
    obtain ⟨u,hu⟩ := exact_at (G X) U (res _ (conjugate p g) y - y)
      (by rw [map_sub,natural,hy,res_comp,(base_torsor p L).over,sub_self])
    obtain ⟨v,rfl⟩ := hf.2 u
    exact ⟨v.toMul,hu⟩
  choose c hc using h
  have hcy (g d : Gal(L/k)) : c (g*d) = g • c d * c g := by
    apply Additive.ofMul.injective
    apply ha
    change a (Additive.ofMul (c (g*d))) =
      a (Additive.ofMul (g • c d) + Additive.ofMul (c g))
    rw [hc,map_add,he,hc,hc,map_sub,res_comp,conjugate_mul]
    abel
  obtain ⟨t,ht⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units c hcy
  obtain ⟨w,hw⟩ := (base_torsor p L).fixed (y - a (Additive.ofMul t)) (by
    intro g
    have eq := hc g
    rw [← ht g,show Additive.ofMul (g • t / t) =
      Additive.ofMul (g • t) - Additive.ofMul t from rfl,map_sub,he] at eq
    rw [map_sub]
    calc
      _ = res _ (conjugate p g) y -
          (res _ (conjugate p g) (a (Additive.ofMul t)) - a (Additive.ofMul t)) - a (Additive.ofMul t) := by abel
      _ = _ := by rw [eq]; abel)
  haveI : Surjective j.left := (base_torsor p L).surj
  refine ⟨w,res_injective _ j ?_⟩
  rw [← natural,hw,map_sub,hy]
  exact (congrArg (fun z => res _ j x - z) (proj_zero (G X) U (f (Additive.ofMul t)))).trans
    (sub_zero _)

end
end ConjectureE.BrauerGeometry.Trace
