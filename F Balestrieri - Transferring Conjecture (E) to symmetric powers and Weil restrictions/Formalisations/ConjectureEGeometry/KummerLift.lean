import ConjectureEGeometry.KummerSequence

/-! # The Kummer lift in actual étale cohomology

The n-th roots of unity form the sheaf-theoretic kernel of multiplication by
n on Gₘ. Whenever multiplication is an epimorphism, the long exact cohomology
sequence identifies the image of H²(μₙ) in H²(Gₘ) with its n-torsion.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
open KummerSequence (rootsOfUnity)
universe u
noncomputable section

variable (X : Scheme.{u}) (n : ℕ)

abbrev kummerInclusion : rootsOfUnity X n ⟶ multiplicativeGroup X :=
  kernel.ι (n • 𝟙 (multiplicativeGroup X))

def kummerMap (i : ℕ) : Sheaf.H.{u} (rootsOfUnity X n) i →+ Sheaf.H.{u} (multiplicativeGroup X) i :=
  Sheaf.H.map (kummerInclusion X n) i

private theorem cohomology_nsmul_id (i : ℕ) (b : Sheaf.H.{u} (multiplicativeGroup X) i) :
    Sheaf.H.map (n • 𝟙 (multiplicativeGroup X)) i b = n • b := by
  let F := Sheaf.functorH.{u} X.smallEtaleTopology i
  change F.map (n • 𝟙 (multiplicativeGroup X)) b = _
  rw [F.map_nsmul, F.map_id]
  rfl

section Epi
variable [Epi (n • 𝟙 (multiplicativeGroup X))]

/-- The kernel in every degree, with the multiplication computed on the actual Ext groups. -/
theorem kummer_image_iff (i : ℕ) (b : Sheaf.H.{u} (multiplicativeGroup X) i) :
    (∃ c : Sheaf.H.{u} (rootsOfUnity X n) i, kummerMap X n i c = b) ↔ n • b = 0 := by
  let α := n • 𝟙 (multiplicativeGroup X)
  let S := ShortComplex.mk (kernel.ι α) α (kernel.condition α)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel α }
  constructor
  · rintro ⟨c, rfl⟩
    rw [← cohomology_nsmul_id]
    change Sheaf.H.map α i (Sheaf.H.map (kernel.ι α) i c) = 0
    rw [← Sheaf.H.map_comp_apply, kernel.condition]
    change (Sheaf.functorH.{u} X.smallEtaleTopology i).map 0 c = 0
    rw [Functor.map_zero]
    rfl
  · intro hb
    apply Ext.covariant_sequence_exact₂ _ hS b
    change Sheaf.H.map (n • 𝟙 (multiplicativeGroup X)) i b = 0
    rwa [cohomology_nsmul_id]

/-- Every n-torsion *Brauer class* lifts to H² of the sheaf μₙ on Xₑₜ. -/
theorem kummer_lift_brauer (b : Brauer X) (hb : n • b = 0) :
    ∃ c : Sheaf.H.{u} (rootsOfUnity X n) 2, kummerMap X n 2 c = b.val := by
  apply (kummer_image_iff X n 2 b.val).2
  exact congrArg Subtype.val hb

end Epi

/-- Invertibility of n on X gives the Kummer lift via the étale root cover. -/
theorem kummer_lift_of_invertible (hn : IsUnit (n : Γ(X, ⊤))) (b : Brauer X) (hb : n • b = 0) :
    ∃ c : Sheaf.H.{u} (rootsOfUnity X n) 2, kummerMap X n 2 c = b.val := by
  haveI := KummerSequence.epi_power_multiplicativeGroup X n hn
  exact kummer_lift_brauer X n b hb

theorem kummer_lift_of_charZero {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (.of k)) (hn : 0 < n) (b : Brauer X) (hb : n • b = 0) :
    ∃ c : Sheaf.H.{u} (rootsOfUnity X n) 2, kummerMap X n 2 c = b.val := by
  apply kummer_lift_of_invertible X n _ b hb
  let φ : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  have hu : IsUnit (n : k) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
  simpa only [map_natCast] using hu.map φ

end
end ConjectureEGeometry.EtaleBrauer
