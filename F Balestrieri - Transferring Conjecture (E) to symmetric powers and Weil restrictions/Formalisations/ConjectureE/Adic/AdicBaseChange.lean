import ConjectureE.SheafLift.SimplyConnectedFirst

/-! # Change of ground field for geometric Kummer cohomology -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Adic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 320000
set_option maxRecDepth 3500

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]
  {X Y X' Y' : Scheme.{0}} {p : Y ⟶ Spec (.of k)} {p' : Y' ⟶ Spec (.of K)}
  {b : Y' ⟶ Y} (hb : IsPullback b p' p (fieldExtensionMap K))

theorem scalar_structure {F : Type} [Field F] [Algebra F Ω] {s : Y ⟶ Spec (.of F)}
    (σ : Gal(Ω/F)) :
    scalarAutomorphism s σ ≫ extensionStructure Ω s =
      extensionStructure Ω s ≫ Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) :=
  pullback.lift_snd ..

end
end ConjectureE.Adic
