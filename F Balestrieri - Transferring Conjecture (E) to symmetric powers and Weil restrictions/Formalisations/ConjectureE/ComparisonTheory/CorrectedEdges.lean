import ConjectureE.ComparisonTheory.ZeroHomotopy

/-! # Carrying corrected edge sections through a change of base -/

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

theorem compare_edges (e : Rel b a s f) (h : Rel b a t g)
    (e' : Rel b' a' f l) (h' : Rel b' a' g r)
    {k : T ⟶ X} (w : j ≫ i = k) (u : Sec (one (μ X n)) U)
    (v : Sec (mid (μ X n)) U₁) (hv : atTest (step (μ X n)) U₁ v = res _ s u - res _ t u) :
    ∃ z : Sec (mid (μ T n)) E,
      (b'.on n).zero ((b.on n).zero v) - ((chain b b' w).on n).zero v =
        res _ l z - res _ r z := by
  subst k
  obtain ⟨B,hB⟩ := composite_homotopy i j n
  let y : Sec (mid (μ T n)) (changed (j ≫ i) U) := atTest B U u
  refine ⟨res _ (chain a a' rfl).toBase y,?_⟩
  rw [b.natural_composite,(chain b b' rfl).natural_zero,← map_sub,hB,hv,map_sub,
    SheafLift.natural,SheafLift.natural]
  change res _ (chain b b' rfl).toBase
    (res _ (changeMap (j ≫ i) s) y - res _ (changeMap (j ≫ i) t) y) = _
  rw [map_sub,res_comp,res_comp,(e.chain e' rfl).natural,(h.chain h' rfl).natural,
    res_comp,res_comp]

theorem corrected_cocycle (e : Rel b a s f) (h : Rel b a t g)
    (e' : Rel b' a' f l) (h' : Rel b' a' g r)
    {k : T ⟶ X} (w : j ≫ i = k) (u : Sec (one (μ X n)) U)
    (v : Sec (mid (μ X n)) U₁) (hv : atTest (step (μ X n)) U₁ v = res _ s u - res _ t u)
    (x : Sec (μ Y n) D₁) (y : Sec (mid (μ T n)) E)
    (hy : ((chain b b' w).on n).zero v +
      atTest (Injective.ι (μ T n)) _ ((b'.on n).coeff x) = res _ l y - res _ r y) :
    Edges.Cocycle l r ((b'.on n).zero ((b.on n).zero v + atTest (Injective.ι (μ Y n)) _ x)) := by
  obtain ⟨z,hz⟩ := compare_edges e h e' h' w u v hv
  rw [map_add,(b'.on n).inc,sub_eq_iff_eq_add.mp hz,add_assoc,hy,sub_add_sub_comm,
    ← map_add,← map_add]
  exact Edges.differential _ _ _

end Link

end
end ConjectureE.SheafLift.Spread
