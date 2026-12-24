import ConjectureE.SheafLift.PrincipalTests
import ConjectureE.CurvePatch.IsolatePoint

/-! # Adjusting a local lift on a punctured neighbourhood -/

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

variable {R A B K : Type} [CommRing R] [CommRing A] [CommRing B] [Field K]
    [Algebra R A] [Algebra R B] [Algebra.Etale R A] [Algebra.Etale R B]
    {M : Ab (space R)} {a : integers (space R) ⟶ two M}

theorem difference_section (f : A →ₐ[R] B) {u : A}
    (x : Sec (one M) (test R (Localization.Away u))) (y : Sec (one M) (test R B))
    (hx : atTest (last M) _ x = value a _) (hy : atTest (last M) _ y = value a _) :
    ∃ z : Sec (nextObj M) (test R (Localization.Away (f u))),
      atTest (Injective.ι (nextObj M)) _ z =
        res (one M) (arrow (loc R (f u))) y - res (one M) (arrow (onBasic f u)) x := by
  apply exact_at (nextObj M)
  rw [map_sub,natural,natural]
  change res (two M) _ (atTest (last M) _ y) - res (two M) _ (atTest (last M) _ x) = 0
  rw [hy,hx,res_value,res_value,sub_self]

theorem adjust_lift (f : A →ₐ[R] B) {u : A}
    (x : Sec (one M) (test R (Localization.Away u))) (y : Sec (one M) (test R B))
    (hy : atTest (last M) _ y = value a _)
    {z : Sec (nextObj M) (test R (Localization.Away (f u)))}
    (hz : atTest (Injective.ι (nextObj M)) _ z =
        res (one M) (arrow (loc R (f u))) y - res (one M) (arrow (onBasic f u)) x)
    (b : B) (e : Sec (mid M) (test R (Localization.Away (loc R b (f u)))))
    (he : atTest (proj M) _ e = res _ (arrow (onBasic (loc R b) (f u))) z) :
    ∃ t : Sec (one M) (test R (Localization.Away b)),
      atTest (last M) _ t = value a _ ∧ Agree ((loc R b).comp f) x t := by
  obtain ⟨d,hd⟩ := extend_test e
  let t := res (one M) (arrow (loc R b)) y - atTest (step M) _ d
  refine ⟨t,by rw [show t = _ - _ from rfl,map_sub,natural,hy,res_value,last_zero,sub_zero],?_⟩
  have H := congrArg (res (one M) (arrow (onBasic (loc R b) (f u)))) hz
  rw [map_sub,res_comp,res_comp,arrow_comp,arrow_comp,onBasic_comp,onBasic_loc] at H
  change res (one M) (arrow (loc R (loc R b (f u)))) t = _
  unfold t
  rw [map_sub,← natural,hd,step_apply,he,natural,H,res_comp,arrow_comp,sub_sub_cancel]
  rfl

variable [Ring.DimensionLEOne R] [IsNoetherianRing R] [IsDomain B]
    {a' : integers (space R) ⟶ two (gm R)}

theorem shrink_lift (f : A →ₐ[R] B) {u : A} (hu : f u ≠ 0)
    (x : Sec (one (gm R)) (test R (Localization.Away u)))
    (y : Sec (one (gm R)) (test R B))
    (hx : atTest (last (gm R)) _ x = value a' _) (hy : atTest (last (gm R)) _ y = value a' _)
    (β : B →+* K) (hβ : β (f u) = 0) :
    ∃ (b : B) (γ : Localization.Away b →+* K),
      (∀ a, γ (algebraMap B _ a) = β a) ∧
      (∀ P : Ideal (Localization.Away b), P.IsPrime →
        algebraMap B _ (f u) ∈ P → P = RingHom.ker γ) ∧
      ∃ t : Sec (one (gm R)) (test R (Localization.Away b)),
        atTest (last (gm R)) _ t = value a' _ ∧ Agree ((loc R b).comp f) x t := by
  haveI := CurvePatch.dimension R B
  haveI := Algebra.FiniteType.isNoetherianRing R B
  haveI : IsDomain (Localization.Away (f u)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hu)
  obtain ⟨z,hz⟩ := difference_section f x y hx hy
  obtain ⟨g,hg,h⟩ := generic_first z
  obtain ⟨b,γ,hγ,eq,hi⟩ := CurvePatch.isolate_and_invert β hu hβ hg
  let m := onBasic (loc R b) (f u)
  have he : IsUnit (m g) := hi _ (loc R (loc R b (f u))).toRingHom m.toRingHom
    (congrArg (fun t => t.toRingHom) (onBasic_loc (loc R b) (f u)).symm)
  obtain ⟨e,he⟩ := h _ m he
  exact ⟨b,γ,hγ,eq,adjust_lift f x y hy hz b e he⟩

end
end ConjectureE.SheafLift
