import ConjectureE.GeometricCohomology.CocyclesOnTests

/-! # Transport of classes after arbitrary finite étale base change -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.EtaleScheme
open SheafLift SheafLift.LowDegree SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}

open CategoryTheory.PreGaloisCategory Topology
variable {U V W D E : Scheme.{0}} {Ω : Type} [Field Ω] {k : Type} [Field k]
    {η : space Ω ⟶ U} {θ : space Ω ⟶ V} {ξ : space Ω ⟶ W}

variable {K : Type} [Field K] {ι : space K ⟶ U} {f : D ⟶ U}
    {a : X ⟶ D} {q : X ⟶ space Ω} {b : Y ⟶ D} {r' : Y ⟶ space K}

variable [IsAlgClosed Ω] [IsAlgClosed K] (d : IsPullback a q f η) (e : IsPullback b r' f ι) (T : fibreFunctor η ≅ fibreFunctor ι) [CharZero k] {p : U ⟶ space k}

theorem finite_source {p : X ⟶ space k} [IsProper p] (hn : 0 < n) (x : GeometricH2 p n) :
    ∃ (F : SheafLift.Level k) (z : H (scalarExtension F p) n 2),
      rootsPullback (toLevel p F) n 2 z = x := by
  obtain ⟨F,z,hz⟩ := ChartAt.finite_representative (p := p) hn x
  exact ⟨F,SliceTest.testClass (baseTest p F) n z,
    (geometric_natural n (baseTest p F).hom (toLevel p F) (𝟙 _) (Category.id_comp _)
      z (extensionProjection (AlgebraicClosure k) p) (toLevel p F) (level_fst p F)
      (Category.comp_id _)).trans hz⟩

end
end ConjectureE.EtaleScheme
