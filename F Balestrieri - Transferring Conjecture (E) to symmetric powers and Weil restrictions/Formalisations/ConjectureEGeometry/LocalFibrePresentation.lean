import ConjectureEGeometry.Localization

/-! # Computing the localized cycle using any product of fields

Each projection from a finite product of fields labels one maximal ideal and
the field point of that factor is sent to this ideal in the spectrum. This
allows the canonical sum of closed points in the étale fibre to be computed
using an arbitrary ring isomorphism with a finite product of fields.
-/
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace ConjectureEGeometry.ZeroCycles.LocalFibrePresentation
noncomputable section
universe u

variable {B : Type u} [CommRing B] {I : Type u} [Fintype I] (Λ : I → Type u) [∀ s, Field (Λ s)]

def projection (e : B ≃+* ((s : I) → Λ s)) (s : I) : B →+* Λ s :=
  (Pi.evalRingHom Λ s).comp e.toRingHom

private def indexEquiv [IsArtinianRing B] (e : B ≃+* ((s : I) → Λ s)) : I ≃ MaximalSpectrum B :=
  let fields : I ≃ (Σ s, PrimeSpectrum (Λ s)) := {
    toFun s := ⟨s, IsLocalRing.closedPoint (Λ s)⟩
    invFun := Sigma.fst
    left_inv _ := rfl
    right_inv := fun ⟨s, t⟩ => congrArg (Sigma.mk s) (Subsingleton.elim _ t) }
  fields.trans <| (PrimeSpectrum.sigmaToPiHomeo Λ).toEquiv.trans <|
    (PrimeSpectrum.comapEquiv e).toEquiv.symm.trans IsArtinianRing.primeSpectrumEquivMaximalSpectrum

private theorem indexEquiv_projection [IsArtinianRing B] (e : B ≃+* ((s : I) → Λ s)) (s : I) :
    (indexEquiv Λ e s).toPrimeSpectrum = PrimeSpectrum.comap (projection Λ e s) (Localization.fieldPoint (Λ s)).val := by
  have h : (Localization.fieldPoint (Λ s)).val = IsLocalRing.closedPoint (Λ s) := Subsingleton.elim _ _
  rw [h]
  rfl

variable {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L] [Module.Finite K L]
    (F : Type u) [Field F] [Algebra K F] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    (i : Spec (.of L) ⟶ X) [IsClosedImmersion i] (hi : i ≫ p = fieldExtensionMap L)

/-- The factor immersion of an arbitrary product decomposition. -/
def productImmersion (Λ : I → Type u) [∀ s, Field (Λ s)] (e : (F ⊗[K] L) ≃+* ((s : I) → Λ s)) (s : I) :
    Spec (.of (Λ s)) ⟶ scalarExtension F p :=
  Spec.map (CommRingCat.ofHom (projection Λ e s)) ≫ LocalizationFibre.tensorImmersion F p i hi

instance (e : (F ⊗[K] L) ≃+* ((s : I) → Λ s)) (s : I) : IsClosedImmersion (productImmersion F p i hi Λ e s) := by
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (projection Λ e s))) :=
    IsClosedImmersion.spec_of_surjective _ ((Function.surjective_eval s).comp e.surjective)
  unfold productImmersion
  infer_instance

theorem fibreCycle_eq_sum_points (Λ : I → Type u) [∀ s, Field (Λ s)] (e : (F ⊗[K] L) ≃+* ((s : I) → Λ s)) :
    Localization.fibreCycle F p i hi =
      ∑ s, point (imagePoint (productImmersion F p i hi Λ e s) (Localization.fieldPoint (Λ s))) := by
  letI : IsArtinianRing (F ⊗[K] L) := isArtinian_of_tower F inferInstance
  let h := indexEquiv Λ e
  let g (j : Localization.Factor K F L) :=
    point (imagePoint (LocalizationFibre.factorImmersion F p i hi j.asIdeal)
      (Localization.fieldPoint (Localization.FactorField K F L j)))
  change (∑ j, g j) = _
  rw [← h.sum_comp g]
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg point
  apply Subtype.ext
  change LocalizationFibre.factorImmersion F p i hi (h s).asIdeal _ =
    LocalizationFibre.tensorImmersion F p i hi (PrimeSpectrum.comap (projection Λ e s) _)
  rw [LocalizationFibre.factorImmersion_apply]
  exact congrArg (LocalizationFibre.tensorImmersion F p i hi) (indexEquiv_projection Λ e s)

theorem fibreCycle_eq_sum_pushforward (Λ : I → Type u) [∀ s, Field (Λ s)] (e : (F ⊗[K] L) ≃+* ((s : I) → Λ s)) :
    Localization.fibreCycle F p i hi =
      ∑ s, pushforward (productImmersion F p i hi Λ e s) (point (Localization.fieldPoint (Λ s))) := by
  simpa only [pushforward_point, Localization.multiplicity_closedImmersion, one_smul] using
    fibreCycle_eq_sum_points F p i hi Λ e

/-- Pushing the unique point of a field spectrum forward along a finite
extension multiplies it by the degree of the field extension. -/
theorem pushforward_fieldPoint (D E : Type u) [Field D] [Field E] [Algebra D E] [Module.Finite D E] :
    pushforward (fieldExtensionMap (K := D) E) (point (Localization.fieldPoint E)) =
      Module.finrank D E • point (Localization.fieldPoint D) := by
  let f := fieldExtensionMap (K := D) E
  have hy : imagePoint f (Localization.fieldPoint E) = Localization.fieldPoint D := Subtype.ext (Subsingleton.elim _ _)
  have unitdeg : (pointDegree (𝟙 _) (Localization.fieldPoint D) : ℤ) = 1 :=
    (degree_point (𝟙 _) _).symm.trans (rationalPoint_degree (𝟙 _) (𝟙 _) (Category.id_comp _))
  have h := pointDegree_comp f (𝟙 _) (Localization.fieldPoint E)
  rw [Category.comp_id, hy, show pointDegree (𝟙 _) (Localization.fieldPoint D) = 1 by exact_mod_cast unitdeg, one_mul] at h
  have deg : (pointDegree f (Localization.fieldPoint E) : ℤ) = Module.finrank D E :=
    (degree_point f _).symm.trans (Localization.degree_field_point D E)
  rw [pushforward_point, show imagePoint (fieldExtensionMap (K := D) E) _ = _ from hy]
  rw [← h, show pointDegree f (Localization.fieldPoint E) = Module.finrank D E by exact_mod_cast deg]

/-- The two iterated proper pushforwards coincide on any commutative square. -/
theorem pushforward_eq_of_comp_eq {A B C D : Scheme.{u}} (i : A ⟶ B) (g : B ⟶ D) (h : A ⟶ C) (k : C ⟶ D)
    [IsProper i] [IsProper g] [IsProper h] [IsProper k] (square : i ≫ g = h ≫ k) (a : Cycle A) :
    pushforward g (pushforward i a) = pushforward k (pushforward h a) := by
  have transport {l r : A ⟶ D} [IsProper l] [IsProper r] (eq : l = r) : pushforward l = pushforward r := by
    subst r
    rfl
  have maps : (pushforward g).comp (pushforward i) = (pushforward k).comp (pushforward h) :=
    (pushforward_comp i g).symm.trans ((transport square).trans (pushforward_comp h k))
  exact DFunLike.congr_fun maps a

end
end ConjectureEGeometry.ZeroCycles.LocalFibrePresentation
