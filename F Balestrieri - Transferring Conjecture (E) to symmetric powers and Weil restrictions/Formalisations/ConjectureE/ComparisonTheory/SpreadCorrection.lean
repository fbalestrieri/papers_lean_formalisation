import ConjectureE.ComparisonTheory.ModelCoboundary
import ConjectureE.ComparisonTheory.CoverTest

/-! # Spreading a trivialization of a degree-two class -/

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

theorem spread_correction [IsAffine S] {d : Y ⟶ S} {c : T ⟶ space Ω} [Flat d]
    (h : IsPullback j c d η) [IsAffine D₁.left] [Surjective D.hom] [Surjective (pair f g).left]
    (ha : a'.Cartesian) (hb : b'.Cartesian)
    (hs : Rel b a s f) (ht : Rel b a t g) (hl : Rel b' a' f l) (hr : Rel b' a' g r)
    {k : T ⟶ X} (w : j ≫ i = k) {z : global (two (μ X n))}
    (u : Sec (one (μ X n)) U) (hu : atTest (last (μ X n)) _ u = onTest z U)
    (v : Sec (mid (μ X n)) U₁) (hv : atTest (step (μ X n)) _ v = res _ s u - res _ t u)
    (hn : 0 < n) {m : global (one (μ T n))} (y : Sec (mid (μ T n)) E)
    (hy : atTest (step (μ T n)) _ y = ((chain a a' w).on n).first u - onTest m E) :
    ∃ F : Stage η, Lifts (μ _ n) ((rootsGlobal n (lower d F ≫ i)).second z) := by
  obtain ⟨x,hx⟩ := correct_difference (hs.chain hl w) (ht.chain hr w) hv hy
  obtain ⟨F,z',hz⟩ := b'.coefficient h hb hn x
  haveI := change_cover (lower d F) D
  haveI := change_pair (lower d F) f g
  have W : liftPoint h F ≫ lower d F ≫ i = k := by
    rw [← Category.assoc,lower,liftPoint_fst,w]
  refine ⟨F,coboundary (liftPoint_cart h F) (extend_cart ha h F) (extend_cart hb h F)
    (hs.chain (rel_canonical _ f) rfl) (ht.chain (rel_canonical _ g) rfl)
    (hl.extend h F) (hr.extend h F) W u hu v hv z' y ?_⟩
  rw [chain_extended h F b b' w,hz]
  exact hx

theorem spread_edges [IsAffine S] {d : Y ⟶ S} {c : T ⟶ space Ω} [Flat d]
    (h : IsPullback j c d η) [IsAffine D₁.left] [Surjective D.hom] [Surjective (pair f g).left]
    (ha : a'.Cartesian) (hs : Rel b a s f) (ht : Rel b a t g)
    {k : T ⟶ X} (w : j ≫ i = k) {z : global (two (μ X n))}
    (u : Sec (one (μ X n)) U) (hu : atTest (last (μ X n)) _ u = onTest z U)
    (v : Sec (mid (μ X n)) U₁) (hv : atTest (step (μ X n)) _ v = res _ s u - res _ t u)
    (hn : 0 < n) {m : global (one (μ T n))} (y : Sec (mid (μ T n)) E)
    (hy : atTest (step (μ T n)) _ y = ((chain a a' w).on n).first u - onTest m E) :
    ∃ F : Stage η, Lifts (μ _ n) ((rootsGlobal n (lower d F ≫ i)).second z) := by
  obtain ⟨l,hl⟩ := exists_rel (canonical j D₁) ha f
  obtain ⟨r,hr⟩ := exists_rel (canonical j D₁) ha g
  exact spread_correction h ha (canonical_cart j D₁) hs ht hl hr w u hu v hv hn y hy

end Link

end
end ConjectureE.SheafLift.Spread
