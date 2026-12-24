import ConjectureE.ComparisonTheory.RefineTest

/-! # Detecting the cocycle identity on a geometric fibre -/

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

namespace Link
variable {a : Link i D U} {b : Link i D₁ U₁}
    {s t : U₁ ⟶ U} {f g : D₁ ⟶ D}

/-- For Cartesian tests a cochain in the degree-zero resolution
satisfies a triangle relation if both its differential and its generic
pullback satisfy that relation. -/
theorem detect_cocycle [IsAffine S] [IsIntegral S] [Flat p] [IsDominant η]
    (h : IsPullback i q p η) (ha : a.Cartesian) (hb : b.Cartesian)
    (hs : Rel b a s f) (ht : Rel b a t g) (v : Sec (mid (μ X n)) U₁)
    (hd : Edges.Cocycle s t (atTest (step (μ X n)) _ v))
    (hv : Edges.Cocycle f g ((b.on n).zero v)) : Edges.Cocycle s t v := by
  intro R x y z h₁ h₂ h₃
  let c := canonical i R
  obtain ⟨x',hx⟩ := exists_rel c hb x
  obtain ⟨y',hy⟩ := exists_rel c hb y
  obtain ⟨z',hz⟩ := exists_rel c hb z
  have e₁ : x' ≫ g = y' ≫ f := (hx.comp ht).cast ha (by rw [h₁]; exact hy.comp hs)
  have e₂ : x' ≫ f = z' ≫ f := (hx.comp hs).cast ha (by rw [h₂]; exact hz.comp hs)
  have e₃ : y' ≫ g = z' ≫ g := (hy.comp ht).cast ha (by rw [h₃]; exact hz.comp ht)
  apply (c.on n).joint_injective (c.coeff_injective h (canonical_cart ..) n)
  · rw [map_add,natural,natural,natural]
    exact hd _ _ _ h₁ h₂ h₃
  · rw [map_add,(hx.square n).zero,(hy.square n).zero,(hz.square n).zero]
    exact hv _ _ _ e₁ e₂ e₃

theorem correct_difference (hs : Rel b a s f) (ht : Rel b a t g)
    {u : Sec (one (μ X n)) U} {v : Sec (mid (μ X n)) U₁}
    (hv : atTest (step (μ X n)) _ v = res _ s u - res _ t u)
    {w : global (one (μ Y n))} {y : Sec (mid (μ Y n)) D}
    (hy : atTest (step (μ Y n)) _ y = (a.on n).first u - onTest w D) :
    ∃ x : Sec (μ Y n) D₁, (b.on n).zero v + atTest (Injective.ι (μ Y n)) _ x =
      res _ f y - res _ g y := by
  obtain ⟨x,hx⟩ := step_exact (μ Y n) (res _ f y - res _ g y - (b.on n).zero v) (by
    rw [map_sub,map_sub,natural,natural,hy,map_sub,map_sub,onTest_res,onTest_res,
      sub_sub_sub_cancel_right,← (b.on n).step_comm,hv,map_sub,(hs.square n).first,
      (ht.square n).first,sub_self])
  exact ⟨x,by rw [hx,add_sub_cancel]⟩

end Link

end
end ConjectureE.SheafLift.Spread
