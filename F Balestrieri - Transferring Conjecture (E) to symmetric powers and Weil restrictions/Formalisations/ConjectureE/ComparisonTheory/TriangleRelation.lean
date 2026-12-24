import ConjectureE.ComparisonTheory.Matching
import ConjectureE.ComparisonTheory.TrianglePull

/-! # Spreading geometric triangle relations to a common model -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Spread
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {Ω : Type} [Field Ω] {X Y S T V W : Scheme.{0}}
    {P Q L M : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω} {i : Y ⟶ X}
    {η : space Ω ⟶ S}

local notation "μ" => KummerSequence.rootsOfUnity
variable {U U₁ U₂ U₃ : X.Etale} {D D₁ D₂ D₃ : Y.Etale}
    {E E₁ E₂ E₃ : T.Etale} {j : T ⟶ Y} {n : ℕ}

open Link
variable {a : Link i D U} {b : Link i D₁ U₁} {c : Link i D₂ U₂}
    {s t : U₁ ⟶ U} {l m r : U₂ ⟶ U₁}
    {f g : D₁ ⟶ D} {l' m' r' : D₂ ⟶ D₁}

theorem matched [IsAffine S] [IsIntegral S] [IsDominant η] [Flat p]
    (h : IsPullback i q p η) (hb : b.Cartesian) (hc : c.Cartesian)
    (hl : Rel c b l l') (hm : Rel c b m m') (hr : Rel c b r r')
    (low : Edges.Spans s t l m r) (high : Edges.Spans f g l' m' r')
    (v : Sec (mid (μ Y n)) D₁)
    (x : Sec (μ X n) U₂) (hx : res _ l' v + res _ m' v - res _ r' v =
      atTest (Injective.ι (μ Y n)) _ ((c.on n).coeff x)) :
    ∃ w : Sec (mid (μ X n)) U₁,
      Edges.Cocycle s t (atTest (step (μ X n)) _ w) ∧
      Edges.Cocycle f g ((b.on n).zero w - v) := by
  obtain ⟨w,hw⟩ := matching h hb v
  have he := hw hc hl hm hr x hx
  refine ⟨w,low.cocycle _ ?_,high.cocycle _ ?_⟩
  · have H := congrArg (atTest (step (μ X n)) _) he
    rw [map_sub,map_add,step_zero,natural,natural,natural] at H
    exact sub_eq_zero.mp H
  · have H' := congrArg (c.on n).zero he
    rw [map_sub,map_add,(c.on n).inc,(hl.square n).zero,(hm.square n).zero,(hr.square n).zero] at H'
    rw [map_sub,map_sub,map_sub,← sub_eq_zero,sub_add_sub_comm,sub_sub_sub_comm,H',hx,sub_self]

theorem descend_triangles [IsAffine S] [IsSeparated p] [Flat p]
    [IsAffine U.left] [IsAffine U₁.left] (h : IsPullback i q p η)
    (ha : a.Cartesian) (hb : b.Cartesian) (hs : Rel b a s f) (ht : Rel b a t g)
    (hn : 0 < n) (y : Sec (one (μ Y n)) D) (v : Sec (mid (μ Y n)) D₁)
    (hv : atTest (step (μ Y n)) _ v = res _ f y - res _ g y) :
    ∃ (F : Stage η) (w : Sec (mid (μ _ n)) (changed (lower p F) U₁)),
      Edges.Cocycle (changeMap (lower p F) s) (changeMap (lower p F) t)
        (atTest (step (μ _ n)) _ w) ∧
      Edges.Cocycle f g (((b.extend h F).on n).zero w - v) := by
  obtain ⟨R,hR,l,m,r,h₁,h₂,h₃,H⟩ := triangle_chart p s t
  let c := canonical i R
  obtain ⟨l',hl⟩ := exists_rel c hb l
  obtain ⟨m',hm⟩ := exists_rel c hb m
  obtain ⟨r',hr⟩ := exists_rel c hb r
  have e₁ : l' ≫ g = m' ≫ f := (hl.comp ht).cast ha (by rw [h₁]; exact hm.comp hs)
  have e₂ : l' ≫ f = r' ≫ f := (hl.comp hs).cast ha (by rw [h₂]; exact hr.comp hs)
  have e₃ : m' ≫ g = r' ≫ g := (hm.comp ht).cast ha (by rw [h₃]; exact hr.comp ht)
  let d := res _ l' v + res _ m' v - res _ r' v
  have hd : atTest (step (μ Y n)) _ d = 0 := by
    dsimp only [d]
    rw [map_sub,map_add,natural,natural,natural,hv]
    exact sub_eq_zero.mpr (Edges.differential _ _ y _ _ _ e₁ e₂ e₃)
  obtain ⟨x,hx⟩ := step_exact _ d hd
  have hc : c.Cartesian := canonical_cart ..
  obtain ⟨F,z,hz⟩ := c.coefficient h hc hn x
  have he : d = atTest (Injective.ι (μ Y n)) _ (((c.extend h F).on n).coeff z) :=
    hx.symm.trans (congrArg (atTest (Injective.ι (μ Y n)) _) hz.symm)
  exact ⟨F,matched (liftPoint_cart h F) (extend_cart hb h F) (extend_cart hc h F)
    (hl.extend h F) (hm.extend h F) (hr.extend h F) (H.change (lower p F)).spans
    (H.pull hb hc hs ht hl hm hr).spans v z he⟩

end
end ConjectureE.SheafLift.Spread
