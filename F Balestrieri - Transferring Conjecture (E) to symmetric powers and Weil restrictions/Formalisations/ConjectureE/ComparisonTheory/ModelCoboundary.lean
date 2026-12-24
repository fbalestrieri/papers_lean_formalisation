import ConjectureE.ComparisonTheory.DetectCocycle
import ConjectureE.ComparisonTheory.CorrectedEdges
import ConjectureE.ComparisonTheory.TestSection

/-! # Descending a corrected coboundary on a flat model -/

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
    {a' : Link j E D} {b' : Link j E₁ D₁}
    {s t : U₁ ⟶ U} {f g : D₁ ⟶ D} {l r : E₁ ⟶ E}

theorem coboundary [IsAffine S] [IsIntegral S] [IsDominant η]
    {d : Y ⟶ S} {c : T ⟶ space Ω} [Flat d] (h : IsPullback j c d η)
    [Surjective D.hom] [Surjective (pair f g).left]
    (ha : a'.Cartesian) (hb : b'.Cartesian)
    (hs : Rel b a s f) (ht : Rel b a t g) (hl : Rel b' a' f l) (hr : Rel b' a' g r)
    {k : T ⟶ X} (w : j ≫ i = k) {z : global (two (μ X n))}
    (u : Sec (one (μ X n)) U) (hu : atTest (last (μ X n)) _ u = onTest z U)
    (v : Sec (mid (μ X n)) U₁) (hv : atTest (step (μ X n)) _ v = res _ s u - res _ t u)
    (x : Sec (μ Y n) D₁) (y : Sec (mid (μ T n)) E)
    (hy : ((chain b b' w).on n).zero v +
      atTest (Injective.ι (μ T n)) _ ((b'.on n).coeff x) = res _ l y - res _ r y) :
    Lifts (μ Y n) ((rootsGlobal n i).second z) := by
  let e := (Brauer.terminalTest Y).hom_ext (f ≫ toTop D) (g ≫ toTop D)
  let t₀ := (b.on n).zero v + atTest (Injective.ι (μ Y n)) _ x
  have he : atTest (step (μ Y n)) _ t₀ =
      res _ f ((a.on n).first u) - res _ g ((a.on n).first u) := by
    dsimp only [t₀]
    rw [map_add,step_zero,add_zero,← (b.on n).step_comm,hv,map_sub,
      (hs.square n).first,(ht.square n).first]
  haveI : Surjective (toTop D).left := inferInstanceAs (Surjective D.hom)
  haveI : Surjective (Edges.side (toTop D) f g e).left :=
    inferInstanceAs (Surjective (pair f g).left)
  refine Edges.coboundary e _ ((a.on n).first u) ?_ t₀ he ?_
  · rw [← (a.on n).last_comm,hu]
    exact (a.terminal n).second z
  · apply detect_cocycle h ha hb hl hr
    · rw [he]
      exact Edges.differential _ _ _
    exact corrected_cocycle hs ht hl hr w u v hv x y hy

theorem link_ext {a b : Link i D U} (h : a.map = b.map) : a = b := by
  cases a; cases b
  simp_all only

theorem chain_extended {d : Y ⟶ S} {c : T ⟶ space Ω}
    (h : IsPullback j c d η) (F : Stage η) (a : Link i D U) (a' : Link j E D)
    {k : T ⟶ X} (w : j ≫ i = k) :
    chain (chain a (canonical (lower d F) D) rfl) (a'.extend h F)
      (show liftPoint h F ≫ lower d F ≫ i = k by rw [← Category.assoc,lower,liftPoint_fst,w]) =
        chain a a' w := by
  have e : (a'.extend h F).map ≫ (canonical (lower d F) D).map ≫ a.map = a'.map ≫ a.map := by
    rw [← Category.assoc,show (a'.extend h F).map ≫ (canonical (lower d F) D).map = a'.map from extend_map ..]
  apply link_ext
  exact e

end Link

end
end ConjectureE.SheafLift.Spread
