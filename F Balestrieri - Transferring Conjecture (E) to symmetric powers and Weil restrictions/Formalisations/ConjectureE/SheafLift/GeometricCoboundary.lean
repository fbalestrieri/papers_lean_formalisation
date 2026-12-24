import ConjectureE.SheafLift.FinitePrimitive
import ConjectureE.SheafLift.PairCocycles

/-! # Recognition of a degree-two coboundary on a cover -/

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

variable {X : Scheme.{0}} {A : Ab X} {U T W : X.Etale}

namespace Edges

theorem glue {a b : W ⟶ U} {l : U ⟶ T} (e : a ≫ l = b ≫ l)
    [Surjective (side l a b e).left] [Surjective l.left] (u : Sec A U)
    (hu : res A a u = res A b u) : ∃ t, res A l t = u := by
  apply descend_pair l
  apply res_injective _ (side l a b e)
  rw [res_comp,res_comp,pullback.lift_fst,pullback.lift_snd,hu]

theorem differential (a b : W ⟶ U) (x : Sec A U) :
    Cocycle a b (res A a x - res A b x) := by
  intro V f g j h₁ h₂ h₃
  simp only [map_sub,res_comp,h₁,h₂,h₃]
  abel

theorem coboundary {a b : W ⟶ U} {l : U ⟶ T} (e : a ≫ l = b ≫ l)
    [Surjective (side l a b e).left] [Surjective l.left]
    (x : Sec (two A) T) (u : Sec (one A) U) (hu : atTest (last A) U u = res _ l x)
    (z : Sec (mid A) W) (hz : atTest (step A) W z = res _ a u - res _ b u)
    (hc : Cocycle a b z) : Lifts A x := by
  obtain ⟨v,hv⟩ := solve_cover e z hc
  obtain ⟨t,ht⟩ := glue e (u - atTest (step A) U v) (by
    rw [← hv,map_sub,natural,natural] at hz
    rw [map_sub,map_sub]
    rw [← sub_eq_zero,sub_sub_sub_comm,← hz,sub_self])
  exact ⟨t,res_injective _ l (by rw [← natural,ht,map_sub,last_zero,sub_zero,hu])⟩

end Edges

variable {k : Type} [Field k] {p : X ⟶ space k} {E F : Level k}
    {C D : ChartAt p E} {n : ℕ}

namespace ChartAt
variable (a b : Arrow D C)

theorem high_comp {R : ChartAt p E} (f g : Arrow R D)
    (e : f.low ≫ a.low = g.low ≫ b.low) : f.high ≫ a.high = g.high ≫ b.high :=
  congrArg Arrow.high (show f.comp a = g.comp b from Arrow.ext_low e)

theorem compatible_cocycle
    (z : Sec (mid (mu X n)) D.T)
    (hl : Edges.Cocycle a.low b.low (atTest (step (mu X n)) _ z))
    (hh : Edges.Cocycle a.high b.high ((D.map n).zero z)) : Edges.Cocycle a.low b.low z := by
  intro V f g t h₁ h₂ h₃
  let R := above (f ≫ D.proj)
  let r : Arrow R D := aboveArrow (f ≫ D.proj) f rfl
  let s : Arrow R D := aboveArrow (f ≫ D.proj) g (by
    rw [← a.level,← Category.assoc,← h₁,Category.assoc,b.level,a.level])
  let u : Arrow R D := aboveArrow (f ≫ D.proj) t (by
    rw [← a.level,← Category.assoc,← h₂,Category.assoc])
  change res _ r.low z + res _ s.low z = res _ u.low z
  apply (R.map n).joint_injective (R.injective n)
  · rw [map_add,natural,natural,natural]
    exact hl _ _ _ h₁ h₂ h₃
  · rw [map_add,(r.square n).zero,(s.square n).zero,(u.square n).zero]
    exact hh _ _ _ (high_comp b a r s h₁) (high_comp a a r u h₂) (high_comp b b s u h₃)

theorem match_edges [Surjective (pair a b).high.left] [Surjective C.V.hom]
    (x : atLevel p (two (mu X n)) E)
    (u : Sec (one (mu X n)) C.T) (hu : atTest (last (mu X n)) _ u = res _ C.proj x)
    (v : Sec (mid (mu _ n)) C.V)
    (z : Sec (mid (mu X n)) D.T)
    (hz : atTest (step (mu X n)) _ z = res _ a.low u - res _ b.low u)
    (he : (D.map n).zero z = res _ a.high v - res _ b.high v) :
    Lifts (mu X n) x := by
  haveI := C.proj_of_surj
  haveI : Surjective (Edges.side C.proj a.low b.low (a.level.trans b.level.symm)).left :=
    (pair a b).surj
  apply Edges.coboundary (a.level.trans b.level.symm) x u hu z hz
  apply compatible_cocycle a b z
  · rw [hz]; exact Edges.differential _ _ _
  · rw [he]; exact Edges.differential _ _ _

theorem pair_surj (C : ChartAt p E) : Surjective (pair C.first C.second).high.left := by
  have h : (pair C.first C.second).high = 𝟙 C.pairs.V := by
    apply pullback.hom_ext
    · exact (pair_high_left ..).trans (Category.id_comp _).symm
    · exact (pair_high_right ..).trans (Category.id_comp _).symm
  rw [h]
  exact inferInstanceAs (Surjective (𝟙 C.pairs.V.left))

end ChartAt

end
end ConjectureE.SheafLift
