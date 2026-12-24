import ConjectureE.SheafLift.GeometricPicard

/-! # The Čech vanishing criterion for connected étale covers -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {A : Ab X} {U : X.Etale}

theorem lift_of_first_zero (h : Subsingleton (Sheaf.H.{0} A 1)) (z : global (nextObj A)) :
    ∃ b : global (mid A), atTest (proj A) _ b = z := by
  obtain ⟨x,rfl⟩ := (sections _).surjective z
  obtain ⟨u,hu⟩ := shift_zero x (h.elim _ _)
  exact ⟨value u _,congrArg (fun m => value m (Brauer.topTest X)) hu⟩

theorem coboundary_of_first_zero (h : Subsingleton (Sheaf.H.{0} A 1))
    (l : U ⟶ Brauer.topTest X) [Surjective l.left] (d : Sec A (pullback l l))
    (hd : Edges.Cocycle (pullback.fst l l) (pullback.snd l l) d) :
    ∃ c : Sec A U, res A (pullback.fst l l) c - res A (pullback.snd l l) c = d := by
  let e := atTest (Injective.ι A) _ d
  have he : Edges.Cocycle (pullback.fst l l) (pullback.snd l l) e := by
    intro W a b c e₁ e₂ e₃
    unfold e
    rw [← natural,← natural,← natural,← map_add,hd a b c e₁ e₂ e₃]
  obtain ⟨b,hb⟩ := Edges.solve l e (by
    intro V x y z ex ey
    apply he <;> simp only [Edges.side,pullback.lift_fst,pullback.lift_snd])
  unfold e at hb
  obtain ⟨z,hz⟩ := descend_pair l (atTest (proj A) _ b) (by
    rw [← natural,← natural,← sub_eq_zero,← map_sub,hb,proj_zero])
  obtain ⟨w,hw⟩ := lift_of_first_zero h z
  obtain ⟨c,hc⟩ := exact_at A U (b - res _ l w) (by rw [map_sub,natural,hw,hz,sub_self])
  refine ⟨c,atTest_injective (Injective.ι A) _ ?_⟩
  rw [map_sub,natural,natural,hc,map_sub,map_sub,res_comp,res_comp,pullback.condition,
    sub_sub_sub_cancel_right]
  exact hb

namespace Cyclic
variable {k : Type} [Field k] {n : ℕ} [NeZero n] (p : X ⟶ space k) {ζ : k}
    (hζ : IsPrimitiveRoot ζ n)

theorem constant_root [IsIntegral U.left] (a : Sec (rootsOfUnity X n) U) :
    ∃ g, a = shift p hζ g U := by
  haveI : Nonempty (⊤ : U.left.Opens) := by simp
  let s : k →+* Γ(U.left,⊤) := scalar (U.hom ≫ p)
  have he : (rootUnit n a).val ^ n = 1 := by rw [← Units.val_pow_eq_pow_val,rootUnit_pow]; rfl
  obtain ⟨m,hm,em⟩ := (hζ.map_of_injective s.injective).eq_pow_of_pow_eq_one he
  refine ⟨Multiplicative.ofAdd (m : ZMod n),rootUnit_injective n U (Units.ext ?_)⟩
  rw [shift_val,show digit (Multiplicative.ofAdd (m : ZMod n)) = m from ZMod.val_natCast_of_lt hm]
  exact em.symm

include p hζ in
theorem cocycle_zero [IsIntegral U.left] (h : Subsingleton (Sheaf.H.{0} (rootsOfUnity X n) 1))
    (l : U ⟶ Brauer.topTest X) [Surjective l.left] (d : Sec (rootsOfUnity X n) (pullback l l))
    (hd : Edges.Cocycle (pullback.fst l l) (pullback.snd l l) d) : d = 0 := by
  obtain ⟨c,rfl⟩ := coboundary_of_first_zero h l d hd
  obtain ⟨g,rfl⟩ := constant_root p hζ c
  rw [shift_res,shift_res,sub_self]

end Cyclic

end
end ConjectureE.SheafLift
