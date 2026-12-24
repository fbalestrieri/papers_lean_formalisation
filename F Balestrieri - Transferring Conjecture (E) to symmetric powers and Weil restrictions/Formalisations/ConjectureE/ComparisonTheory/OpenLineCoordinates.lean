import ConjectureE.ComparisonTheory.OpenLineChart

/-! # Sections of relative affine space through a prescribed point -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace SectionLift

open ConjectureE.ComparisonTheory Lefschetz.Analytic
variable {X Y S T B : Scheme.{0}} {p : B ⟶ Spec CField} {f : X ⟶ B}

variable {R : Type} [CommRing R] {ι : Type}

abbrev affine_space (R ι : Type) [CommRing R] :=
  sp (MvPolynomial.C : R →+* MvPolynomial ι R)

/-- An affine-space coordinate section taking a specified value at a
rational base point. The coefficients are pulled back from the field. -/
theorem coordinate (p : Spec (.of R) ⟶ Spec CField)
    (x : Spec CField ⟶ Spec (.of (MvPolynomial ι R)))
    (hx : x ≫ affine_space R ι ≫ p = 𝟙 _) :
    ∃ v : Spec (.of R) ⟶ Spec (.of (MvPolynomial ι R)),
      v ≫ affine_space R ι = 𝟙 _ ∧ (x ≫ affine_space R ι) ≫ v = x := by
  obtain ⟨a,rfl⟩ := sp_surjective (A := ℂ) p
  obtain ⟨b,rfl⟩ := sp_surjective (B := ℂ) x
  let c := (MvPolynomial.C : R →+* MvPolynomial ι R)
  have he : b.comp (c.comp a) = RingHom.id ℂ := by
    apply RingHom.ext
    have H : sp (b.comp (c.comp a)) = sp (RingHom.id ℂ) := by
      rw [← sp_comp,← sp_comp,sp_id]
      exact hx
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective H))
  let t (i : ι) := a (b (MvPolynomial.X i))
  refine ⟨sp (MvPolynomial.eval t),?_,?_⟩
  · rw [affine_space,sp_comp,← sp_id]
    exact congrArg sp (RingHom.ext fun r => MvPolynomial.eval_C ..)
  · rw [affine_space,sp_comp,sp_comp]
    apply congrArg sp
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,MvPolynomial.eval_C]
      rfl
    · intro i
      rw [RingHom.comp_apply,MvPolynomial.eval_X]
      exact DFunLike.congr_fun he (b (MvPolynomial.X i))

end SectionLift
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
