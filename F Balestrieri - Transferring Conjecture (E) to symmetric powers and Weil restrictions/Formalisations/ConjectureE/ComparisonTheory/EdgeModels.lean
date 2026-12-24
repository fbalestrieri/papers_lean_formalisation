import ConjectureE.ComparisonTheory.TriangleRelation
import ConjectureE.ComparisonTheory.Realize

/-! # Descent of degree-two classes given models of the two lower levels -/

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
variable {a : Link i D U} {b : Link i D₁ U₁}
    {s t : U₁ ⟶ U} {f g : D₁ ⟶ D}

def HasModel (h : IsPullback i q p η) (x : Sheaf.H.{0} (μ Y n) 2) : Prop :=
  ∃ (F : Stage η) (z : Sheaf.H.{0} (μ (pullback p F.down) n) 2),
    rootsPullback (liftPoint h F) n 2 z = x

theorem HasModel.trans {h : IsPullback i q p η} {x : Sheaf.H.{0} (μ Y n) 2} (F : Stage η)
    (hx : HasModel (liftPoint_cart h F) x) : HasModel h x := by
  obtain ⟨G,y,hy⟩ := hx
  let v := (transition_cart (p := p) F G).isoPullback.hom
  have he : liftPoint h (F.comp G) ≫ v = liftPoint (liftPoint_cart h F) G := by
    apply pullback.hom_ext
    · rw [Category.assoc,show v ≫ pullback.fst (pullback.snd p F.down) G.down =
        transition p F G from IsPullback.isoPullback_hom_fst _,liftPoint_transition,liftPoint_fst]
    · rw [Category.assoc,show v ≫ pullback.snd (pullback.snd p F.down) G.down =
        pullback.snd p (F.comp G).down from IsPullback.isoPullback_hom_snd _,
        liftPoint_snd,liftPoint_snd]
      rfl
  exact ⟨F.comp G,rootsPullback v n 2 y,by
    rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,he,hy]⟩

theorem of_edges [IsAffine S] [IsSeparated p] [Flat p] [IsAffine U.left] [IsAffine U₁.left]
    [Surjective U.hom] [Surjective (pair s t).left]
    [Surjective D.hom] [Surjective (pair f g).left] (h : IsPullback i q p η)
    (ha : a.Cartesian) (hb : b.Cartesian) (hs : Rel b a s f) (ht : Rel b a t g)
    (hn : 0 < n) (z : global (two (μ Y n))) (y : Sec (one (μ Y n)) D)
    (hy : atTest (last (μ Y n)) _ y = onTest z D)
    (v : Sec (mid (μ Y n)) D₁)
    (hv : atTest (step (μ Y n)) _ v = res _ f y - res _ g y) :
    HasModel h (cohom _ z) := by
  obtain ⟨F,w,hl,hh⟩ := descend_triangles h ha hb hs ht hn y v hv
  haveI := change_cover (lower p F) U
  haveI := change_pair (lower p F) s t
  exact ⟨F,realize (hs.extend h F) (ht.extend h F) z y hy v hv w hl hh⟩

end
end ConjectureE.SheafLift.Spread
