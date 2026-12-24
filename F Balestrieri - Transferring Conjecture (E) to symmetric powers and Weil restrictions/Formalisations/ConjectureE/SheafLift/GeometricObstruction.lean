import ConjectureE.SheafLift.GeometricTestUnits
import ConjectureE.SheafLift.GeometricLevelChange

/-! # Killing the geometric obstruction with a larger Kummer level -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] inverse_additive inverse_left

attribute [local instance] field_etale
variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ space k) {E F : Level k}

variable {n m : ℕ}

abbrev Roots (p : X ⟶ space k) (n : ℕ) (E : Level k) := atLevel p (rootsOfUnity X n) E

theorem scalar_cycle [CharZero k] [IsProper p] [GeometricallyIntegral p]
    (c : Gal(E/k) → Gal(E/k) → Gal(E/k) → Roots p n E) (hc : Cycle (conjugate p) c) :
    ∃ b : Gal(E/k) → Gal(E/k) → Gal(E/k) → atField (gm k) E,
      Cycle (onField k E) b ∧ (∀ g h l, n • b g h l = 0) ∧
      ∀ g h l, scalarUnits p E (b g h l) = atTest (kummerInclusion X n) _ (c g h l) := by
  have H := scalar_units_bijective p E
  choose b hb using fun g h l => H.2 (atTest (kummerInclusion X n) _ (c g h l))
  refine ⟨b,?_,?_,hb⟩
  · intro s g h l
    apply H.1
    rw [map_add,map_add,map_add,scalar_action,hb,hb,hb,hb,hb,← natural,
      ← map_add,← map_add,hc,map_add]
  intro g h l
  apply H.1
  rw [map_nsmul,hb,map_zero]
  exact (root_iff n _ _).mp ⟨_,rfl⟩

theorem scalar_primitive
    (b : Gal(F/k) → Gal(F/k) → atField (gm k) F) (hb : ∀ g j, m • b g j = 0) :
    ∃ d : Gal(F/k) → Gal(F/k) → Roots p m F, ∀ g j l,
      atTest (kummerInclusion X m) _ (delta (conjugate p) d g j l) =
        scalarUnits p F (delta (onField k F) b g j l) := by
  choose d hd using fun g j => (root_iff m _ (scalarUnits p F (b g j))).mpr
    (by rw [← map_nsmul,hb,map_zero])
  refine ⟨d,fun g j l => ?_⟩
  simp only [delta,map_sub,map_add,natural,hd,scalar_action]

theorem obstruction_killed [NumberField k] [IsProper p] [GeometricallyIntegral p]
    (hn : 0 < n) (c : Gal(E/k) → Gal(E/k) → Gal(E/k) → Roots p n E)
    (hc : Cycle (conjugate p) c) :
    ∃ (F : Level k) (h : E ≤ F) (m : ℕ), 0 < m ∧ ∃ (e : n ∣ m)
      (d : Gal(F/k) → Gal(F/k) → Roots p m F), ∀ g j l,
      delta (conjugate p) d g j l =
        atTest (larger X e) _ (res _ (down p h)
          (c (restrictGal h g) (restrictGal h j) (restrictGal h l))) := by
  obtain ⟨b,hb,ht,eq⟩ := scalar_cycle p c hc
  obtain ⟨F,h,m,hm,e,v,hv,kill⟩ := finite_order_primitive hn b hb ht
  obtain ⟨d,hd⟩ := scalar_primitive p v kill
  refine ⟨F,h,m,hm,e,d,fun g j l => atTest_injective (kummerInclusion X m) _ ?_⟩
  rw [hd,hv,upThree,scalar_higher,eq,larger_at,natural]

end
end ConjectureE.SheafLift.Third
