import ConjectureEGeometry.PrincipalBaseChangeComponents
import ConjectureEGeometry.ChowGenericMultiplicity
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Scheme multiplicities at the generic points of components

Localizing a scheme stalk at the prime of a component gives the actual
scheme stalk at the generic point of that component. Thus its length
does not depend on the closed point where the local formula is applied.
-/
open AlgebraicGeometry CategoryTheory
namespace ConjectureEGeometry.GenericMultiplicity
open PrincipalBaseChange
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false

/-- The canonical morphism from the spectrum of a scheme stalk is flat. -/
theorem flat_fromSpecStalk (Z : Scheme.{u}) (y : Z) : Flat (Z.fromSpecStalk y) := by
  obtain ⟨U,hu,hy,_⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : Z.Opens) from trivial)
  rw [← hu.fromSpecStalk_eq_fromSpecStalk hy]
  unfold IsAffineOpen.fromSpecStalk
  haveI : Flat (Spec.map (Z.presheaf.germ U y hy)) := by
    let x : U := ⟨y,hy⟩
    letI := TopCat.Presheaf.algebra_section_stalk Z.presheaf x
    letI := hu.isLocalization_stalk x
    exact Flat.SpecMap_iff.mpr (IsLocalization.flat _ (hu.primeIdealOf x).asIdeal.primeCompl)
  infer_instance

/-- The stalk of the local spectrum at its prime P and the scheme stalk at
the image of P are canonically isomorphic. -/
def stalkLocalRingEquiv (Z : Scheme.{u}) (y : Z) (P : PrimeSpectrum (Z.presheaf.stalk y)) :
    Localization.AtPrime P.asIdeal ≃+* Z.presheaf.stalk (Z.fromSpecStalk y P) := by
  let f := Z.fromSpecStalk y
  let g := f.stalkMap P
  let A := Z.presheaf.stalk (f P)
  let B := (Spec (Z.presheaf.stalk y)).presheaf.stalk P
  letI : Algebra A B := g.hom.toAlgebra
  haveI : Flat f := flat_fromSpecStalk Z y
  haveI : Module.Flat A B := Flat.stalkMap f P
  haveI : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom g.hom)
  haveI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let e : A ≃+* B := RingEquiv.ofBijective g.hom ⟨FaithfulSMul.algebraMap_injective A B, f.stalkMap_surjective P⟩
  exact (Spec.stalkIso (Z.presheaf.stalk y) P).commRingCatIsoToRingEquiv.symm.trans e.symm

def componentLength {Z : Scheme.{u}} (T : irreducibleComponents Z) : ℕ∞ :=
  Module.length (Z.presheaf.stalk (genericPoints.ofComponent T).val) (Z.presheaf.stalk (genericPoints.ofComponent T).val)

theorem localLength_eq_componentLength {Z : Scheme.{u}} (y : Z) (T : ComponentsAt Z y) :
    localLength (componentAtPrimeEquiv Z y T) (Z.presheaf.stalk y) = componentLength T.val := by
  rw [localLength_self]
  let P := componentPrimePoint Z y T
  have e := stalkLocalRingEquiv Z y P
  let A := Localization.AtPrime P.asIdeal
  let B := Z.presheaf.stalk (Z.fromSpecStalk y P)
  letI : Algebra A B := e.toRingHom.toAlgebra
  have h := ((LinearEquiv.ofBijective (Algebra.linearMap A B) e.bijective).length_eq).trans
    (Module.length_eq_of_surjective (M := B) e.surjective)
  change Module.length A A = _
  unfold componentLength
  exact h.trans (congrArg (fun x : Z => Module.length (Z.presheaf.stalk x) (Z.presheaf.stalk x))
    (componentPrimePoint_image Z y T))

end
end ConjectureEGeometry.GenericMultiplicity
