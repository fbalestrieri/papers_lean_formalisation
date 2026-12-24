import ConjectureEGeometry.ChowNormalizedCurve

/-! # Residue degrees of scheme morphisms

Residue degrees multiply under composition. For a finite map of affine
schemes, the degree at a closed point is the degree of the field extension
formed by the two maximal ideal quotients.
-/
open CategoryTheory AlgebraicGeometry
namespace ConjectureEGeometry.ChowFiniteOrder
open ZeroCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u

def degreeAt {S T : Scheme.{u}} (f : S ⟶ T) (x : S) : ℕ := fieldDegree (f.residueFieldMap x).hom

theorem degreeAt_comp {S T Y : Scheme.{u}} (f : S ⟶ T) (g : T ⟶ Y) (x : S) :
    degreeAt (f ≫ g) x = degreeAt g (f x) * degreeAt f x := by
  unfold degreeAt
  rw [Scheme.residueFieldMap_comp]
  exact fieldDegree_comp _ _

theorem degreeAt_immersion {S T : Scheme.{u}} (f : S ⟶ T) [SurjectiveOnStalks f] (x : S) :
    degreeAt f x = 1 := by
  let r := f.residueFieldMap x
  have surj : Function.Surjective r := by
    have H : Function.Surjective (T.residue (f x) ≫ r) := by
      rw [Scheme.residue_residueFieldMap]
      exact (S.residue_surjective _).comp (f.stalkMap_surjective _)
    exact fun a => by obtain ⟨b,hb⟩ := H a; exact ⟨T.residue _ b,hb⟩
  letI := r.hom.toAlgebra
  exact Module.finrank_of_bijective_algebraMap ⟨r.hom.injective,surj⟩

private theorem degreeAt_fieldMap (E L : Type u) [Field E] [Field L] [Algebra E L] [Module.Finite E L] :
    degreeAt (fieldExtensionMap (K := E) L) (Localization.fieldPoint L).val = Module.finrank E L := by
  let f := fieldExtensionMap (K := E) L
  let x := Localization.fieldPoint L
  have eq := LocalFibrePresentation.pushforward_fieldPoint E L
  rw [pushforward_point] at eq
  have hi : imagePoint f x = Localization.fieldPoint E := Subtype.ext (Subsingleton.elim _ _)
  rw [show imagePoint (fieldExtensionMap (K := E) L) (Localization.fieldPoint L) = _ from hi] at eq
  have h := congrArg (FreeAbelianGroup.coeff (Localization.fieldPoint E)) eq
  have one : FreeAbelianGroup.coeff (Localization.fieldPoint E) (point (Localization.fieldPoint E)) = 1 := by
    classical
    simp [point, FreeAbelianGroup.coeff]
  simpa only [map_nsmul, one, nsmul_eq_mul, mul_one, Nat.cast_inj] using h

attribute [local instance] Ideal.Quotient.field

private theorem quotientMap_point {B : Type u} [CommRing B] (Q : Ideal B) [Q.IsMaximal] :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk Q))) (Localization.fieldPoint (B ⧸ Q)).val =
      (⟨Q,inferInstance⟩ : PrimeSpectrum B) := by
  rw [show (Localization.fieldPoint (B ⧸ Q)).val = (⊥ : PrimeSpectrum (B ⧸ Q)) from Subsingleton.elim _ _]
  exact PrimeSpectrum.ext (Ideal.mk_ker (I := Q))

theorem spec_residueDegree {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    (Q : Ideal B) [Q.IsMaximal] :
    fieldDegree ((Spec.map (CommRingCat.ofHom (algebraMap A B))).residueFieldMap (⟨Q,inferInstance⟩ : PrimeSpectrum B)).hom =
      (Q.under A).inertiaDeg Q := by
  let P := Q.under A
  haveI : P.IsMaximal := inferInstanceAs (Q.under A).IsMaximal
  let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let a := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P))
  let b := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk Q))
  let h := fieldExtensionMap (K := A ⧸ P) (B ⧸ Q)
  have sq : b ≫ f = h ≫ a := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  haveI : IsClosedImmersion a := IsClosedImmersion.spec_of_quotient_mk (R := .of A) P
  haveI : IsClosedImmersion b := IsClosedImmersion.spec_of_quotient_mk (R := .of B) Q
  have e := congrArg (fun t => degreeAt t (Localization.fieldPoint (B ⧸ Q)).val) sq
  simp only [degreeAt_comp, degreeAt_immersion b, degreeAt_immersion a, one_mul, mul_one,
    h,degreeAt_fieldMap, b,quotientMap_point] at e
  exact e.trans (Ideal.inertiaDeg_algebraMap (p := P) (P := Q)).symm

end
end ConjectureEGeometry.ChowFiniteOrder
