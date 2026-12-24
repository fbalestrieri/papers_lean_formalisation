import ConjectureE.ComparisonTheory.SpreadCorrection

/-! # Affine representatives and charts for the vanishing of a Kummer class -/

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
variable {z : global (two (μ X n))}

theorem edge_data [CompactSpace (pairs U).left] {A : Ab X} {c : global (two A)}
    (u : Sec (one A) U) (hu : atTest (last A) U u = onTest c U) :
    ∃ (R : X.Etale) (_ : IsAffine R.left) (s t : R ⟶ U) (_ : Surjective (pair s t).left)
      (v : Sec (mid A) R), atTest (step A) _ v = res _ s u - res _ t u := by
  let d := res _ (left U) u - res _ (right U) u
  have hd : atTest (last A) _ d = 0 := by
    dsimp only [d]
    rw [map_sub,natural,natural,hu,onTest_res,onTest_res,sub_self]
  obtain ⟨R,l,hR,hl,v,hv⟩ := affine_step d hd
  refine ⟨R,hR,l ≫ left U,l ≫ right U,by rw [pair_eta]; exact hl,v,?_⟩
  rw [hv,show d = _ - _ from rfl,map_sub,res_comp,res_comp]

theorem vertex_data [CompactSpace X] {A : Ab X} (c : global (two A)) :
    ∃ (U : X.Etale) (_ : IsAffine U.left) (_ : Surjective U.hom)
      (u : Sec (one A) U), atTest (last A) _ u = onTest c U := by
  haveI : CompactSpace (Brauer.topTest X).left := inferInstanceAs (CompactSpace X)
  obtain ⟨U,l,u,hU,_,hs,hu⟩ := sheafEpi_singleAffineCover (last A) c
  rw [(Brauer.terminalTest _).hom_ext l (toTop U)] at hs hu
  exact ⟨U,hU,hs,u,hu⟩

theorem primitive [IsAffineHom i] [IsAffine U.left] (u : Sec (one (μ X n)) U)
    (hu : atTest (last (μ X n)) _ u = onTest z U)
    (he : Lifts (μ Y n) ((rootsGlobal n i).second z)) :
    ∃ (D : Y.Etale) (_ : IsAffine D.left) (l : D ⟶ changed i U) (_ : Surjective l.left)
      (m : global (one (μ Y n))) (y : Sec (mid (μ Y n)) D),
      atTest (step (μ Y n)) _ y = (((canonical i U).pre l).on n).first u - onTest m D := by
  obtain ⟨m,hm⟩ := he
  let a := canonical i U
  haveI : IsAffine (changed i U).left := a.affine (canonical_cart ..)
  let d := (a.on n).first u - onTest m (changed i U)
  have hd : atTest (last (μ Y n)) _ d = 0 := by
    dsimp only [d,onTest]
    rw [map_sub,← (a.on n).last_comm,hu,onTest,(a.terminal n).second,natural,hm,sub_self]
  obtain ⟨D,l,hD,hl,y,hy⟩ := affine_step d hd
  have hs : Rel (a.pre l) a (𝟙 U) l := Category.comp_id _
  have hx := (hs.square n).first u
  rw [res_id] at hx
  refine ⟨D,hD,l,hl,m,y,?_⟩
  rw [hy,show d = _ - _ from rfl,map_sub,onTest_res,← hx]

end
end ConjectureE.SheafLift.Spread
