import ConjectureE.BrauerGeometry.WeightTransport

/-! # Descent data after correcting lifted arrows by transition units -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight
open SheafLift SheafLift.RootTrace Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

open Third
variable {C D E F : Chart f z}

variable (L : Trivialization f z)
namespace Trivialization

/-- The extra root-of-unity factor cancels the ambiguity in the choice
of lift of the arrow. The result is a cocycle over the ordinary site. -/
def correction (s : L.Tag C) (t : L.Tag D) (g : Map C D) : Sec (mid (G Y)) D.U.test :=
  g.lift - atTest (Injective.ι (G Y)) _ (units D.U (Additive.ofMul (L.unit s t g)))

theorem step_correction (s : L.Tag C) (t : L.Tag D) (g : Map C D) :
    atTest (step (G Y)) _ (L.correction s t g) = res _ g.base.site C.prim - D.prim := by
  rw [correction,map_sub,g.step_lift,step_zero,sub_zero]

theorem correction_comp (s : L.Tag C) (t : L.Tag D) (u : L.Tag E) (g : Map C D) (h : Map D E) :
    L.correction s u (g.comp h) = res _ h.base.site (L.correction s t g) + L.correction t u h := by
  rw [correction,g.lift_comp,L.comp s t]
  change _ - atTest (Injective.ι (G Y)) _ (units E.U
    (Additive.ofMul (Units.map h.base.hom.toMonoidHom (L.unit s t g)) +
      Additive.ofMul (L.unit t u h))) = _
  rw [map_add,map_add,units_res,natural,correction,correction,map_sub]
  abel

theorem correction_adjust (s : L.Tag C) (t : L.Tag D) (g : Map C D) (u : Sec (μ X n) D.a.P.test) :
    L.correction s t (g.adjust u) = L.correction s t g := by
  rw [correction,g.lift_adjust,L.adjust]
  change _ - atTest (Injective.ι (G Y)) _ (units D.U
    (Additive.ofMul (L.unit s t g) + Additive.ofMul (Units.map D.r.toMonoidHom (D.a.P.scalar u)))) = _
  rw [map_add,map_add,correction]
  abel

theorem correction_eq (s : L.Tag C) (t : L.Tag D) (g h : Map C D)
    (e : g.base = h.base) (e' : g.twist.base = h.twist.base) :
    L.correction s t g = L.correction s t h := by
  obtain ⟨u,hu,_⟩ := Arrow.difference g.twist h.twist e'
  have eq : g.adjust u = h := by
    cases g
    cases h
    simp only [Map.adjust] at hu e ⊢
    congr
  rw [← eq,correction_adjust]

end Trivialization

end
end ConjectureE.Gabber.Twist.Weight
