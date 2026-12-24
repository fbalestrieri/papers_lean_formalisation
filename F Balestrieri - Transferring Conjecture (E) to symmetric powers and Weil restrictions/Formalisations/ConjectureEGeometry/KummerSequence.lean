import ConjectureEGeometry.KummerCover

/-! # The Kummer short exact sequence on the small étale site

Sheafifying the `n`th-power endomorphism of units gives an epimorphism when
`n` is invertible. Define the sheaf of `n`th roots of unity by its kernel.
-/
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
namespace ConjectureEGeometry.KummerSequence
noncomputable section
universe v

/-- Multiplication by `n` on the étale sheaf `Gₘ` is an epimorphism. -/
theorem epi_power_multiplicativeGroup (S : Scheme.{v}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    Epi (n • 𝟙 (EtaleBrauer.multiplicativeGroup S)) := by
  let F := presheafToSheaf S.smallEtaleTopology AddCommGrpCat.{v}
  let φ := n • 𝟙 (EtaleBrauer.unitsPresheaf S)
  haveI : Sheaf.IsLocallySurjective (F.map φ) :=
    (Presheaf.isLocallySurjective_presheafToSheaf_map_iff S.smallEtaleTopology φ).mpr
      (KummerCover.locallySurjective_unitsPresheaf S n hn)
  have e : Epi (F.map φ) := inferInstance
  dsimp only [φ] at e
  rw [Functor.map_nsmul, F.map_id] at e
  exact e

/-- The kernel sheaf of multiplication by `n`, or `μₙ`. -/
abbrev rootsOfUnity (S : Scheme.{v}) (n : ℕ) : Sheaf S.smallEtaleTopology AddCommGrpCat.{v} :=
  kernel (n • 𝟙 (EtaleBrauer.multiplicativeGroup S))

/-- `μₙ → Gₘ → Gₘ` with its two actual morphisms. -/
def sequence (S : Scheme.{v}) (n : ℕ) : ShortComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{v}) :=
  ShortComplex.mk (kernel.ι (n • 𝟙 (EtaleBrauer.multiplicativeGroup S))) _ (kernel.condition _)

end
end ConjectureEGeometry.KummerSequence
