import ConjectureEGeometry.BrauerFunctorExt
import ConjectureEGeometry.BrauerFunctorSite
import ConjectureEGeometry.KummerLift

/-! # Naturality of the Kummer map under pullback

Pullback of roots of unity induces restriction in étale cohomology with
coefficients in μₙ. The Kummer square commutes in every degree. In degree two
and for positive n, the map takes values in the cohomological Brauer group.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
open KummerSequence (rootsOfUnity)
noncomputable section
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
local instance : (etaleInverseImage f).Additive := Functor.additive_of_preserves_binary_products _
local instance : (etaleInverseImage f).IsLeftAdjoint := (etaleAdj f).isLeftAdjoint

/-- The pullback of a root of unity is a root of unity. -/
def inverseImageRoots (n : ℕ) : (etaleInverseImage f).obj (rootsOfUnity Y n) ⟶ rootsOfUnity X n :=
  kernel.lift _ ((etaleInverseImage f).map (kummerInclusion Y n) ≫ inverseImageUnits f) (by
    have h := congrArg (etaleInverseImage f).map (kernel.condition (n • 𝟙 (multiplicativeGroup Y)))
    rw [(etaleInverseImage f).map_comp, (etaleInverseImage f).map_nsmul, (etaleInverseImage f).map_id, (etaleInverseImage f).map_zero,
      Preadditive.comp_nsmul, Category.comp_id] at h
    rw [Preadditive.comp_nsmul, Category.comp_id, ← Preadditive.nsmul_comp, h, Limits.zero_comp])

@[reassoc (attr := simp)] theorem inverseImageRoots_inclusion (n : ℕ) :
    inverseImageRoots f n ≫ kummerInclusion X n = (etaleInverseImage f).map (kummerInclusion Y n) ≫ inverseImageUnits f :=
  kernel.lift_ι _ _ _

/-- Restriction for the actual `n`th-root sheaves on the small étale sites. -/
def rootsPullback (n i : ℕ) : Sheaf.H.{u} (rootsOfUnity Y n) i →+ Sheaf.H.{u} (rootsOfUnity X n) i :=
  ((Ext.mk₀ (inverseImageRoots f n)).postcomp _ (Nat.add_zero i)).comp
    (((Ext.mk₀ ((inverseImageConstant f).inv.app (AddCommGrpCat.of (ULift.{u} ℤ)))).precomp _ (Nat.zero_add i)).comp
      ((etaleInverseImage f).mapExtAddHom _ _ i))

/-- The Kummer square commutes in every cohomological degree. -/
theorem kummer_pullback_natural (n i : ℕ) (a : Sheaf.H.{u} (rootsOfUnity Y n) i) :
    cohomologicalPullback f i (kummerMap Y n i a) = kummerMap X n i (rootsPullback f n i a) := by
  change extPost (extPre _ ((extPost a (kummerInclusion Y n)).mapExactFunctor (etaleInverseImage f))) _ =
    extPost (extPost (extPre _ (a.mapExactFunctor (etaleInverseImage f))) (inverseImageRoots f n)) (kummerInclusion X n)
  rw [map_post, pre_post, post_post, post_post, inverseImageRoots_inclusion]

theorem kummer_annihilated (Z : Scheme.{u}) (n i : ℕ) (a : Sheaf.H.{u} (rootsOfUnity Z n) i) :
    n • kummerMap Z n i a = 0 := by
  let H := Sheaf.functorH.{u} Z.smallEtaleTopology i
  have hz := congrArg H.map (kernel.condition (n • 𝟙 (multiplicativeGroup Z)))
  rw [H.map_comp, H.map_nsmul, H.map_id, H.map_zero] at hz
  have eq := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hz) a
  simpa [kummerMap, H] using eq

/-- The Kummer map with codomain the torsion subgroup, for positive modulus. -/
def kummerBrauer (Z : Scheme.{u}) (n : ℕ) (hn : 0 < n) :
    Sheaf.H.{u} (rootsOfUnity Z n) 2 →+ Brauer Z :=
  (kummerMap Z n 2).codRestrict _ fun a => by
    change IsOfFinAddOrder (kummerMap Z n 2 a)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, kummer_annihilated Z n 2 a⟩

@[simp] theorem kummerBrauer_val (Z : Scheme.{u}) (n : ℕ) (hn : 0 < n) (a : Sheaf.H.{u} (rootsOfUnity Z n) 2) :
    (kummerBrauer Z n hn a).val = kummerMap Z n 2 a := rfl

theorem kummerBrauer_natural (n : ℕ) (hn : 0 < n) (a : Sheaf.H.{u} (rootsOfUnity Y n) 2) :
    brauerPullback f (kummerBrauer Y n hn a) = kummerBrauer X n hn (rootsPullback f n 2 a) := by
  apply Subtype.ext
  exact kummer_pullback_natural f n 2 a

end
end ConjectureEGeometry.EtaleBrauer
