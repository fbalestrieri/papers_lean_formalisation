import ConjectureE.SheafLift.KummerTrace

/-! # Kummer transfer under arbitrary cartesian base change -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive direct_exact

variable {f : X ⟶ Y} {a : S ⟶ T} {h : S ⟶ X} {g : T ⟶ Y}
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    [IsFinite a] [Flat a] [LocallyOfFinitePresentation a]

theorem norm_square (sq : IsPullback h a f g) (n : ℕ) :
    norm f n ≫ direct g n =
      (etaleDirectImage f).map (direct h n) ≫ (directImageSquare sq).app (μ S n) ≫
        (etaleDirectImage g).map (norm a n) := by
  apply (cancel_mono ((etaleDirectImage g).map (kummerInclusion T n))).mp
  rw [Category.assoc,direct_inc,← Category.assoc,norm_inc,Category.assoc,finiteFlatNorm_square sq,
    Category.assoc,Category.assoc,← Functor.map_comp,norm_inc,Functor.map_comp,
    ← Category.assoc ((directImageSquare sq).app _)]
  let α := directImageSquare sq
  have E := α.naturality (kummerInclusion S n)
  rw [Functor.comp_map,Functor.comp_map] at E
  rw [← E,Category.assoc ((etaleDirectImage f).map ((etaleDirectImage h).map _)),
    ← Category.assoc ((etaleDirectImage f).map (direct h n)),
    ← Functor.map_comp,direct_inc,Functor.map_comp,Category.assoc]

theorem base_change (sq : IsPullback h a f g) (b : H X n r) :
    rootsPullback g n r (tr f n r b) = tr a n r (rootsPullback h n r b) := by
  let α := directImageSquare sq
  let τ := pullPushMate (etaleAdj h) (etaleAdj g) α
  apply transport_ext_square (etaleDirectImage f) (etaleInverseImage g)
    (etaleInverseImage h) (etaleDirectImage a) τ b
    (constantDiagonal f Z) (norm f n) ((inverseImageConstant g).inv.app Z) (inverseImageRoots g n)
    ((inverseImageConstant h).inv.app Z) (inverseImageRoots h n) (constantDiagonal a Z) (norm a n)
  · exact mate_constant_square (etaleAdj h) (etaleAdj g) α ((inverseImageConstant h).app Z)
      ((inverseImageConstant g).app Z) (constantDiagonal f Z) (constantDiagonal a Z)
      (constantDiagonal_square sq Z)
  · apply mate_norm_square (etaleAdj h) (etaleAdj g) α (inverseImageRoots h n) (inverseImageRoots g n)
    exact norm_square sq n

end
end ConjectureE.SheafLift.RootTrace
