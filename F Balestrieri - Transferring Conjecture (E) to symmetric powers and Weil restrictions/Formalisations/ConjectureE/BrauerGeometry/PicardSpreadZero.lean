import ConjectureE.BrauerGeometry.PicardSpreadUnits

/-! # Triviality of a line bundle descends to a finite type stage -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Picard
open Infinitesimal SheafLift SheafLift.Spread SheafLift.Spread.Link SheafLift.RootTrace
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open CategoryTheory.Abelian Opposite
attribute [local instance] inverse_additive inverse_left
local notation "G" => multiplicativeGroup
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 890000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} {i : Y ⟶ X}
variable {Ω : Type} [Field Ω] {S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω}
    {η : space Ω ⟶ S} {U : X.Etale} {D : Y.Etale} {a : Link i D U}
variable {U₁ : X.Etale} {D₁ : Y.Etale} {b : Link i D₁ U₁}
    {s t : U₁ ⟶ U} {f g : D₁ ⟶ D}

/-- Descent datum for a trivialization on an affine étale cover. -/
def Written (s t : U₁ ⟶ U) (x : Pic.Rep X) (d : Sec (G X) U₁) : Prop :=
  ∃ v : Sec (mid (G X)) U, atTest (proj (G X)) _ v = value x U ∧
    atTest (Injective.ι (G X)) _ d = res _ s v - res _ t v

theorem written (s t : U₁ ⟶ U) (x : Pic.Rep X)
    (v : Sec (mid (G X)) U) (hv : atTest (proj (G X)) _ v = value x U) :
    ∃ d, Written s t x d := by
  obtain ⟨d,hd⟩ := exact_at (G X) _ (res _ s v - res _ t v)
    (by rw [map_sub,natural,natural,hv,res_value,res_value,sub_self])
  exact ⟨d,v,hv,hd⟩

namespace Written
variable {x : Pic.Rep X} {d : Sec (G X) U₁}

theorem move (H : Written s t x d) (hs : Rel b a s f) (ht : Rel b a t g) :
    Written f g (Pic.inverse i x) ((coeff b).coeff d) := by
  obtain ⟨v,hv,hd⟩ := H
  refine ⟨(coeff a).zero v,Pic.at_proj _ _ _ hv,?_⟩
  rw [← (coeff b).inc,hd,map_sub,(coeff_square hs).zero,(coeff_square ht).zero]

theorem coboundary (H : Written s t x d) (hz : Pic.cls x = 0) :
    ∃ c : Sec (G X) U, d = res _ s c - res _ t c := by
  obtain ⟨v,hv,hd⟩ := H
  obtain ⟨z,hz⟩ := (Pic.cls_zero x).mp hz
  obtain ⟨c,hc⟩ := exact_at (G X) U (v - onTest z U)
    (by rw [map_sub,hv,onTest,natural,hz,res_value,sub_self])
  refine ⟨c,atTest_injective (Injective.ι (G X)) _ ?_⟩
  rw [hd,map_sub,natural,natural,hc,map_sub,map_sub,onTest_res,onTest_res,sub_sub_sub_cancel_right]

theorem vanish [Surjective U.hom] [Surjective (pair s t).left]
    (H : Written s t x d) (c : Sec (G X) U) (hc : d = res _ s c - res _ t c) :
    Pic.cls x = 0 := by
  obtain ⟨v,hv,hd⟩ := H
  haveI : Surjective (toTop U).left := inferInstanceAs (Surjective U.hom)
  have e : s ≫ toTop U = t ≫ toTop U := (Brauer.terminalTest _).hom_ext _ _
  haveI : Surjective (Edges.side (toTop U) s t e).left :=
    inferInstanceAs (Surjective (pair s t).left)
  obtain ⟨z,hz⟩ := Edges.glue e (v - atTest (Injective.ι (G X)) U c) (by
    rw [map_sub,map_sub,← sub_eq_zero,sub_sub_sub_comm,← hd,← natural,← natural,
      ← map_sub,← hc,sub_self])
  refine (Pic.cls_zero x).mpr ⟨z,res_injective _ (toTop U) ?_⟩
  rw [← natural,hz,map_sub,hv,proj_zero,sub_zero,res_value]

end Written

theorem written_zero [IsAffine S] [Flat p] [Surjective U.hom] [IsAffine U.left]
    [Surjective (pair s t).left] {x : Pic.Rep X} {d : Sec (G X) U₁}
    (h : IsPullback i q p η) (ha : a.Cartesian) (hb : b.Cartesian)
    (hs : Rel b a s f) (ht : Rel b a t g) (H : Written s t x d)
    (he : cohomologicalPullback i 1 (Pic.cls x) = 0) :
    ∃ F : Stage η, cohomologicalPullback (lower p F) 1 (Pic.cls x) = 0 := by
  obtain ⟨c,hc⟩ := (H.move hs ht).coboundary ((Pic.pull_cls i x).symm.trans he)
  obtain ⟨F,z,hz⟩ := coefficient h a ha c
  haveI := change_cover (lower p F) U
  haveI := change_pair (lower p F) s t
  refine ⟨F,?_⟩
  rw [Pic.pull_cls]
  apply (H.move (rel_canonical (lower p F) s) (rel_canonical (lower p F) t)).vanish z
  apply coeff_injective (liftPoint_cart h F) (b.extend h F) (extend_cart hb h F)
  have e : chain (canonical (lower p F) U₁) (b.extend h F) (liftPoint_fst h F) = b :=
    link_ext (extend_map ..)
  rw [← coeff_chain _ _ (liftPoint_fst h F),e,hc,map_sub,
    (coeff_square (hs.extend h F)).coeff,(coeff_square (ht.extend h F)).coeff,hz]

theorem spread_zero [IsAffine S] [Flat p] [QuasiCompact p] (h : IsPullback i q p η)
    (x : Pic.H X) (he : cohomologicalPullback i 1 x = 0) :
    ∃ F : Stage η, cohomologicalPullback (lower p F) 1 x = 0 := by
  haveI := QuasiCompact.compactSpace_of_compactSpace p
  haveI : CompactSpace (Brauer.topTest X).left := inferInstanceAs (CompactSpace X)
  obtain ⟨z,rfl⟩ := Pic.onto x
  obtain ⟨U,l,v,hU,_,hs,hv⟩ := sheafEpi_singleAffineCover (proj (G X)) (value z (Brauer.topTest X))
  haveI : Surjective U.hom := by
    have e : l = toTop U := (Brauer.terminalTest _).hom_ext _ _
    rw [e] at hs
    exact hs
  haveI := DivisionTheory.standard_pairs U
  have h' : atTest (proj (G X)) _ v = value z U := by
    rw [show l = toTop U from (Brauer.terminalTest _).hom_ext _ _] at hv
    rwa [res_value] at hv
  obtain ⟨d,hd⟩ := written (left U) (right U) z v h'
  exact written_zero h (canonical_cart i U) (pairs_cart (canonical_cart i U))
    (canonical i U).pairs_left (canonical i U).pairs_right hd he

end
end ConjectureE.BrauerGeometry.Picard
