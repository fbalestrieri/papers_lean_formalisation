import ConjectureE.BrauerGeometry.WeightDifference

/-! # Simultaneous adjustment along an affine chart cover -/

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
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

variable {C D E F : Chart f z} {T V W : Y.Etale}
namespace Trivialization
variable (L : Trivialization f z)

theorem enough (x : Y) : ∃ (C : Chart f z) (_ : L.Tag C), x ∈ Set.range C.U.map := by
  obtain ⟨a,s,hs,hp,t⟩ := Refine.lift_point z (𝟙 X) (f x)
  obtain ⟨U,v,r,w,hw,hr,hv⟩ := Refine.above (T := Brauer.topTest Y) (𝟙 X) f
    ((Category.comp_id _).trans (Category.id_comp _).symm) a s hp x t
  let C : Chart f z := ⟨U,a,r,hr⟩
  obtain ⟨D,g,y,hy,⟨b⟩⟩ := L.cover C w
  have he : v.left = U.map := (Category.comp_id _).symm.trans (MorphismProperty.Over.w v)
  refine ⟨D,b,y,?_⟩
  rw [← g.base.comm,Scheme.Hom.comp_apply,hy]
  exact (congrArg (· w) he.symm).trans hw

open SheafLift
variable {ι : Type} (P : ι → Chart f z) (s : ∀ i, L.Tag (P i))

include s in
theorem adjust_cover :
    ∃ b : ∀ i, Sec (mid (G Y)) (P i).U.test, ∀ (T : Y.Etale) (i j : ι)
      (u : T ⟶ (P i).U.test) (v : T ⟶ (P j).U.test),
      res _ u (b i) - res _ v (b j) = L.difference (s i) (s j) u v := by
  classical
  let U : ι → Y.Etale := fun i => (P i).U.test
  let d (T : Y.Etale) (a b : SheafLift.Tags U T) := L.difference (s a.1) (s b.1) a.2 b.2
  let a (T : Y.Etale) (x : SheafLift.Tags U T) :=
    d T x (Classical.choice (show Nonempty (SheafLift.Tags U T) from ⟨x⟩))
  have ha (T : Y.Etale) (x y : SheafLift.Tags U T) : a T x - a T y = d T x y := by
    exact L.difference_sub ..
  haveI := injective_underlying (mid (G Y))
  obtain ⟨b,hb⟩ := adjust_family U (I := (mid (G Y)).obj) a
  refine ⟨b,fun T i j u v => ?_⟩
  let x : SheafLift.Tags U T := ⟨i,u⟩
  let y : SheafLift.Tags U T := ⟨j,v⟩
  refine Eq.trans ?_ (ha T x y)
  refine hb T x y ?_
  intro V l
  rw [ha,ha]
  exact (L.difference_res (s i) (s j) u v l).symm

end Trivialization

end
end ConjectureE.Gabber.Twist.Weight
