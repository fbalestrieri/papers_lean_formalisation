import ConjectureE.BrauerGeometry.WeightCommon
import ConjectureE.BrauerGeometry.WeightIndependent

/-! # Gluing the corrected arrows on the small étale site -/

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

/-- Simultaneous realizations of two sections of the family of probes. -/
structure Pair (i : T ⟶ C.U.test) (j : T ⟶ D.U.test) where
  target : Chart f z
  tag : L.Tag target
  v : target.U.test ⟶ T
  fst : Map C target
  snd : Map D target
  first : fst.base.site = v ≫ i
  second : snd.base.site = v ≫ j

variable {L} {i : T ⟶ C.U.test} {j : T ⟶ D.U.test}
namespace Pair

def value (P : L.Pair i j) (s : L.Tag C) (t : L.Tag D) : Sec (mid (G Y)) P.target.U.test :=
  L.correction s P.tag P.fst - L.correction t P.tag P.snd

theorem along (P : L.Pair i j) (s : L.Tag C) (t : L.Tag D) (u : L.Tag E)
    (r : Map P.target E) :
    res _ r.base.site (P.value s t) =
      L.correction s u (P.fst.comp r) - L.correction t u (P.snd.comp r) := by
  rw [value,map_sub,L.correction_comp s P.tag u,L.correction_comp t P.tag u,
    add_sub_add_right_eq_sub]

theorem overlap (P Q : L.Pair i j) (s : L.Tag C) (t : L.Tag D)
    (a : V ⟶ P.target.U.test) (b : V ⟶ Q.target.U.test) (e : a ≫ P.v = b ≫ Q.v) :
    res _ a (P.value s t) = res _ b (Q.value s t) := by
  apply eq_locally
  intro x
  obtain ⟨E,u,l,g,h,w,hw,hg,hh⟩ := Refine.tagged L a b x
  refine ⟨_,l,w,hw,?_⟩
  rw [res_comp,res_comp,← hg,← hh,P.along s t u,Q.along s t u]
  apply congrArg₂ (· - ·)
  · apply L.correction_same
    change (P.fst.base.thenMap g.base).site = (Q.fst.base.thenMap h.base).site
    rw [Probe.Map.site_comp,Probe.Map.site_comp,P.first,Q.first,hg,hh,
      Category.assoc,Category.assoc,← Category.assoc a,e,Category.assoc]
  · apply L.correction_same
    change (P.snd.base.thenMap g.base).site = (Q.snd.base.thenMap h.base).site
    rw [Probe.Map.site_comp,Probe.Map.site_comp,P.second,Q.second,hg,hh,
      Category.assoc,Category.assoc,← Category.assoc a,e,Category.assoc]

end Pair

theorem paired (i : T ⟶ C.U.test) (j : T ⟶ D.U.test) (L : Trivialization f z) :
    Covers (fun P : L.Pair i j => P.v) := by
  intro x
  obtain ⟨E,u,l,g,h,w,hw,hg,hh⟩ := Refine.tagged L i j x
  exact ⟨⟨E,u,l,g,h,hg,hh⟩,w,hw⟩

theorem glue_pairs (s : L.Tag C) (t : L.Tag D) (i : T ⟶ C.U.test) (j : T ⟶ D.U.test) :
    ∃ b : Sec (mid (G Y)) T, ∀ P : L.Pair i j, res _ P.v b = P.value s t :=
  glue_cover _ (L.paired i j) (fun P => P.value s t)
    (fun _ P Q a b e => P.overlap Q s t a b e)

end Trivialization

end
end ConjectureE.Gabber.Twist.Weight
