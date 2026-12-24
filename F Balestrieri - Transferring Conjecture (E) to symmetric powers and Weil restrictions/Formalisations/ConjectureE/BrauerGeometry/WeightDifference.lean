import ConjectureE.BrauerGeometry.WeightPairs

/-! # The cocycle identity for differences of local frames -/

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

def difference (s : L.Tag C) (t : L.Tag D) (i : T ⟶ C.U.test) (j : T ⟶ D.U.test) :
    Sec (mid (G Y)) T := (glue_pairs s t i j).choose

theorem difference_on (s : L.Tag C) (t : L.Tag D) (i : T ⟶ C.U.test) (j : T ⟶ D.U.test)
    (u : L.Tag E) (l : E.U.test ⟶ T) (g : Map C E) (h : Map D E)
    (hg : g.base.site = l ≫ i) (hh : h.base.site = l ≫ j) :
    res _ l (L.difference s t i j) = L.correction s u g - L.correction t u h :=
  (glue_pairs s t i j).choose_spec ⟨E,u,l,g,h,hg,hh⟩

theorem difference_res (s : L.Tag C) (t : L.Tag D) (i : T ⟶ C.U.test) (j : T ⟶ D.U.test)
    (v : V ⟶ T) :
    res _ v (L.difference s t i j) = L.difference s t (v ≫ i) (v ≫ j) := by
  apply eq_locally
  intro x
  obtain ⟨E,u,l,g,h,w,hw,hg,hh⟩ := Refine.tagged L (v ≫ i) (v ≫ j) x
  refine ⟨_,l,w,hw,?_⟩
  rw [res_comp,L.difference_on s t _ _ u l g h hg hh]
  exact L.difference_on s t i j u (l ≫ v) g h (by rw [Category.assoc,hg]) (by rw [Category.assoc,hh])

theorem step_difference (s : L.Tag C) (t : L.Tag D) (i : T ⟶ C.U.test) (j : T ⟶ D.U.test) :
    atTest (step (G Y)) T (L.difference s t i j) =
      res _ i C.prim - res _ j D.prim := by
  apply eq_locally
  intro x
  obtain ⟨E,u,l,g,h,w,hw,hg,hh⟩ := Refine.tagged L i j x
  refine ⟨_,l,w,hw,?_⟩
  rw [← natural,L.difference_on s t _ _ u l g h hg hh,map_sub,L.step_correction,
    L.step_correction,hg,hh,map_sub,res_comp,res_comp,sub_sub_sub_cancel_right]

theorem difference_sub (s : L.Tag C) (t : L.Tag D) (u : L.Tag E)
    (i : T ⟶ C.U.test) (j : T ⟶ D.U.test) (k : T ⟶ E.U.test) :
    L.difference s u i k - L.difference t u j k = L.difference s t i j := by
  apply eq_locally
  intro x
  obtain ⟨F,v,l,g,h,w,hw,hg,hh⟩ := Refine.tagged L i j x
  obtain ⟨A,b,r,p,q,y,hy,hp,hq⟩ := Refine.tagged L (𝟙 F.U.test) (l ≫ k) w
  refine ⟨_,r ≫ l,y,(congrArg l.left hy).trans hw,?_⟩
  rw [Category.comp_id] at hp
  have eg : (g.comp p).base.site = (r ≫ l) ≫ i := by
    rw [show (g.comp p).base.site = _ from g.base.site_comp p.base,hp,hg,Category.assoc]
  have eh : (h.comp p).base.site = (r ≫ l) ≫ j := by
    rw [show (h.comp p).base.site = _ from h.base.site_comp p.base,hp,hh,Category.assoc]
  have eq : q.base.site = (r ≫ l) ≫ k := by rw [Category.assoc,hq]
  rw [map_sub,L.difference_on s u _ _ b _ _ _ eg eq,L.difference_on t u _ _ b _ _ _ eh eq,
    L.difference_on s t _ _ b _ _ _ eg eh,sub_sub_sub_cancel_right]

end Trivialization

end
end ConjectureE.Gabber.Twist.Weight
