import ConjectureEGeometry.LocalFibrePresentation
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Base change of proper pushforward on zero-cycles

For a map over a field, its scalar extension is the pullback along the
projection from the scalar extension of the target. The two projections
give the compatibility of the geometric tensor fibres with this map.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section

namespace ConjectureEGeometry.ZeroCycles.LocalBaseChange

universe u
variable {K : Type u} [Field K] (F : Type u) [Field F] [Algebra K F]
variable {X Y : Scheme.{u}} (g : X ⟶ Y) (p : Y ⟶ Spec (.of K))

/-- The proper-map comparison uses the actual scalar extension of `g`. -/
def map : scalarExtension F (g ≫ p) ⟶ scalarExtension F p :=
  pullback.lift (extensionProjection F (g ≫ p) ≫ g) (extensionStructure F (g ≫ p))
    (by rw [Category.assoc]; exact pullback.condition)

@[reassoc] theorem map_projection : map F g p ≫ extensionProjection F p =
    extensionProjection F (g ≫ p) ≫ g := pullback.lift_fst ..

@[reassoc] theorem map_structure : map F g p ≫ extensionStructure F p = extensionStructure F (g ≫ p) :=
  pullback.lift_snd ..

theorem isPullback_map : IsPullback (map F g p) (extensionProjection F (g ≫ p)) (extensionProjection F p) g :=
  IsPullback.of_right (h₁₂ := extensionStructure F p) (h₂₂ := p)
    (by rw [map_structure]; exact (IsPullback.of_hasPullback (g ≫ p) (fieldExtensionMap F)).flip)
    (map_projection F g p) (IsPullback.of_hasPullback p (fieldExtensionMap F)).flip

instance [IsProper g] : IsProper (map F g p) :=
  MorphismProperty.of_isPullback (isPullback_map F g p).flip inferInstance

section IteratedFactors
open Localization

variable (K) (D E : Type u) [Field D] [Field E] [Algebra K D] [Algebra K E]
    [Algebra D E] [IsScalarTower K D E] [Module.Finite K D] [CharZero K]

/-- Scalar action of the original residue field on each factor after base change. -/
abbrev factorAlgebra (m : Factor K F D) : Algebra D (FactorField K F D m) :=
  ((Ideal.Quotient.mk m.asIdeal).comp (Algebra.TensorProduct.includeRight (R := K)
    (A := F) (B := D)).toRingHom).toAlgebra

attribute [local instance] factorAlgebra

private def rightFactorEquiv : (D ⊗[K] F) ≃ₐ[D] ((m : Factor K F D) → FactorField K F D m) where
  __ := (Algebra.TensorProduct.comm K D F).toRingEquiv.trans (tensorEquiv K F D).toRingEquiv
  commutes' d := by
    funext m
    letI : IsArtinianRing (F ⊗[K] D) := isArtinian_of_tower F inferInstance
    letI := tensor_etale K F D
    letI := Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[K] D)
    exact congrFun ((IsArtinianRing.equivPi (F ⊗[K] D)).commutes (1 ⊗ₜ[K] d)) m

/-- The factors above each maximal quotient of `F ⊗ D` are the spectrum
of the base change of `E/D` to that very quotient. This gives the full
iterated product presentation of the upper tensor algebra. -/
def iteratedTensorEquiv : (F ⊗[K] E) ≃+* ((m : Factor K F D) → (FactorField K F D m) ⊗[D] E) := by
  classical
  exact (Algebra.TensorProduct.comm K F E).toRingEquiv.trans <|
    (Algebra.TensorProduct.cancelBaseChange K D E E F).symm.toRingEquiv.trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := E) (A₁ := E)) (rightFactorEquiv K F D)).toRingEquiv.trans <|
    (Algebra.TensorProduct.piRight D E E (FactorField K F D)).toRingEquiv.trans <|
    RingEquiv.piCongrRight fun m ↦ (Algebra.TensorProduct.comm D E (FactorField K F D m)).toRingEquiv

@[simp] theorem iteratedTensorEquiv_tmul (f : F) (e : E) (m : Factor K F D) :
    iteratedTensorEquiv K F D E (f ⊗ₜ[K] e) m = (algebraMap F (FactorField K F D m) f) ⊗ₜ[D] e := by
  change ((rightFactorEquiv K F D) (1 ⊗ₜ[K] f) m) ⊗ₜ[D] e = _
  change ((tensorEquiv K F D) (f ⊗ₜ[K] 1) m) ⊗ₜ[D] e = _
  exact congrArg (· ⊗ₜ[D] e) (congrFun ((tensorEquiv K F D).commutes f) m)

/-- The extension of the residue-field map to the two scalar-extension algebras. -/
abbrev tensorMap : (F ⊗[K] D) →ₐ[F] (F ⊗[K] E) :=
  Algebra.TensorProduct.map (AlgHom.id F F) (IsScalarTower.toAlgHom K D E)

/-- On each factor the tensor map is the canonical scalar inclusion from
the residue field of the lower factor. -/
theorem iteratedTensorEquiv_tensorMap (x : F ⊗[K] D) (m : Factor K F D) :
    iteratedTensorEquiv K F D E (tensorMap K F D E x) m =
      algebraMap (FactorField K F D m) ((FactorField K F D m) ⊗[D] E) (Ideal.Quotient.mk m.asIdeal x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul f d =>
    rw [tensorMap, Algebra.TensorProduct.map_tmul, iteratedTensorEquiv_tmul]
    change (algebraMap F (FactorField K F D m) f) ⊗ₜ[D] (algebraMap D E d) =
      (Ideal.Quotient.mk m.asIdeal (f ⊗ₜ[K] d)) ⊗ₜ[D] 1
    rw [← mul_one (algebraMap D E d), ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def]
    apply congrArg (· ⊗ₜ[D] (1 : E))
    change (Ideal.Quotient.mk m.asIdeal (1 ⊗ₜ[K] d)) * (Ideal.Quotient.mk m.asIdeal (f ⊗ₜ[K] 1)) = _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

variable [CharZero D] [Module.Finite D E]

/-- The double index: a lower factor and an upper factor over it. -/
abbrev IteratedFactor := (m : Factor K F D) × Factor D (FactorField K F D m) E

abbrev IteratedFactorField (s : IteratedFactor K F D E) := FactorField D (FactorField K F D s.1) E s.2

/-- A product presentation by fields indexed by the two-step geometric fibre. -/
def iteratedFactorsEquiv : (F ⊗[K] E) ≃+* ((s : IteratedFactor K F D E) → IteratedFactorField K F D E s) := by
  let e := (iteratedTensorEquiv K F D E).trans (RingEquiv.piCongrRight fun m ↦
    (tensorEquiv D (FactorField K F D m) E).toRingEquiv)
  let unc : (∀ m : Factor K F D, ∀ j : Factor D (FactorField K F D m) E,
      FactorField D (FactorField K F D m) E j) ≃+* ((s : IteratedFactor K F D E) → IteratedFactorField K F D E s) :=
    { (Equiv.piCurry (fun m j ↦ FactorField D (FactorField K F D m) E j)).symm with map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  exact e.trans unc

theorem upperProjection_tensorMap (x : F ⊗[K] D) (s : IteratedFactor K F D E) :
    iteratedFactorsEquiv K F D E (tensorMap K F D E x) s =
      algebraMap (FactorField K F D s.1) (IteratedFactorField K F D E s) (Ideal.Quotient.mk s.1.asIdeal x) := by
  rcases s with ⟨m, j⟩
  change tensorEquiv D (FactorField K F D m) E (iteratedTensorEquiv K F D E (tensorMap K F D E x) m) j = _
  rw [iteratedTensorEquiv_tensorMap]
  exact congrFun ((tensorEquiv D (FactorField K F D m) E).commutes _) j

omit [Algebra K E] [IsScalarTower K D E] [Module.Finite K D] [CharZero K] in
/-- Above one specified lower factor, the sum of the relative degrees of
the field factors of the upper tensor algebra is exactly `[E : D]`. -/
theorem sum_iterated_factor_degrees (m : Factor K F D) :
    ∑ j : Factor D (FactorField K F D m) E,
      Module.finrank (FactorField K F D m) (FactorField D (FactorField K F D m) E j) =
        Module.finrank D E := by
  exact sum_factor_degrees D (FactorField K F D m) E

end IteratedFactors

section Immersions
open Localization LocalizationFibre LocalFibrePresentation

variable {D E : Type u} [Field D] [Field E] [Algebra K D] [Algebra K E] [Algebra D E]
    [IsScalarTower K D E]
variable (iD : Spec (.of D) ⟶ Y) (hD : iD ≫ p = fieldExtensionMap D)
    (iE : Spec (.of E) ⟶ X) (hE : iE ≫ (g ≫ p) = fieldExtensionMap E)
    (over : iE ≫ g = fieldExtensionMap (K := D) E ≫ iD)

include over

/-- Naturality of the closed-point tensor spectra before splitting either
algebra into its field factors. -/
theorem tensorImmersion_map :
    tensorImmersion F (g ≫ p) iE hE ≫ map F g p =
      Spec.map (CommRingCat.ofHom (tensorMap K F D E).toRingHom) ≫ tensorImmersion F p iD hD := by
  apply pullback.hom_ext
  · change (_ ≫ map F g p) ≫ extensionProjection F p = (_ ≫ _) ≫ extensionProjection F p
    rw [Category.assoc, map_projection, ← Category.assoc, tensorImmersion_projection,
      Category.assoc, over, Category.assoc, tensorImmersion_projection, ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ iD)
    unfold tensorToSource fieldExtensionMap
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext d
    rfl
  · change (_ ≫ map F g p) ≫ extensionStructure F p = (_ ≫ _) ≫ extensionStructure F p
    rw [Category.assoc, map_structure, tensorImmersion_structure, Category.assoc, tensorImmersion_structure,
      ← Spec.map_comp]
    apply congrArg Spec.map
    ext f
    exact ((tensorMap K F D E).commutes f).symm

attribute [local instance] factorAlgebra
variable [CharZero K] [CharZero D] [Module.Finite K D] [Module.Finite D E]

/-- On each component labelled `(m,j)`, the proper-map comparison is the
finite residue-field map followed by the inclusion of lower component `m`. -/
theorem productImmersion_map (s : IteratedFactor K F D E) :
    productImmersion F (g ≫ p) iE hE (IteratedFactorField K F D E) (iteratedFactorsEquiv K F D E) s ≫ map F g p =
      fieldExtensionMap (K := FactorField K F D s.1) (IteratedFactorField K F D E s) ≫ factorImmersion F p iD hD s.1.asIdeal := by
  rw [productImmersion, Category.assoc, tensorImmersion_map F g p iD hD iE hE over, factorImmersion,
    ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ tensorImmersion F p iD hD)
  unfold fieldExtensionMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r ↦ upperProjection_tensorMap K F D E r s

variable [Module.Finite K E] [IsClosedImmersion iE] [IsClosedImmersion iD]

/-- In the pushforward of this tensor fibre, each lower point has
multiplicity `[E : D]`, independently of its splitting over `F`. -/
theorem pushforward_fibreCycle [IsProper g] :
    pushforward (map F g p) (fibreCycle F (g ≫ p) iE hE) =
      Module.finrank D E • fibreCycle F p iD hD := by
  rw [fibreCycle_eq_sum_pushforward F (g ≫ p) iE hE (IteratedFactorField K F D E) (iteratedFactorsEquiv K F D E),
    map_sum, Fintype.sum_sigma, fibreCycle, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  let lower := point (imagePoint (factorImmersion F p iD hD m.asIdeal) (fieldPoint (FactorField K F D m)))
  calc
    _ = ∑ j : Factor D (FactorField K F D m) E,
        Module.finrank (FactorField K F D m) (FactorField D (FactorField K F D m) E j) • lower := by
      apply Finset.sum_congr rfl
      intro j _
      let s : IteratedFactor K F D E := ⟨m, j⟩
      let top := productImmersion F (g ≫ p) iE hE (IteratedFactorField K F D E) (iteratedFactorsEquiv K F D E) s
      let below := factorImmersion F p iD hD m.asIdeal
      let fields := fieldExtensionMap (K := FactorField K F D m) (IteratedFactorField K F D E s)
      change pushforward (map F g p) (pushforward top (point (fieldPoint (IteratedFactorField K F D E s)))) = _
      rw [pushforward_eq_of_comp_eq top (map F g p) fields below (productImmersion_map F g p iD hD iE hE over s)]
      change pushforward below (pushforward (fieldExtensionMap _) (point (fieldPoint (IteratedFactorField K F D E s)))) = _
      rw [pushforward_fieldPoint, map_nsmul, pushforward_point, multiplicity_closedImmersion, one_smul]
    _ = _ := by rw [← Finset.sum_smul, sum_iterated_factor_degrees K F D E m]

end Immersions

section Cycles
open Localization
variable [CharZero K] [IsProper g] [LocallyOfFiniteType p]

/-- Proper pushforward and localization commute on each actual closed point. -/
theorem pushforward_localizePoint (x : ClosedPoint X) :
    pushforward (map F g p) (localizePoint F (g ≫ p) x) =
      multiplicity g x • localizePoint F p (imagePoint g x) := by
  let y := imagePoint g x
  let D := Y.residueField y.val
  let E := X.residueField x.val
  letI : Algebra K D := (baseFieldMap p y).hom.toAlgebra
  letI : Algebra K E := (baseFieldMap (g ≫ p) x).hom.toAlgebra
  letI : Algebra D E := (g.residueFieldMap x.val).hom.toAlgebra
  letI : IsScalarTower K D E := IsScalarTower.of_algebraMap_eq' <|
    congrArg CommRingCat.Hom.hom (baseFieldMap_comp g p x)
  letI : Module.Finite K D := baseFieldMap_finite p y
  letI : Module.Finite K E := baseFieldMap_finite (g ≫ p) x
  letI : Module.Finite D E := residueFieldMap_finite g x
  letI : CharZero D := charZero_of_injective_algebraMap (algebraMap K D).injective
  letI := isClosed_singleton_iff_isClosedImmersion.mp x.property
  letI := isClosed_singleton_iff_isClosedImmersion.mp y.property
  exact pushforward_fibreCycle (D := D) (E := E) F g p
    (Y.fromSpecResidueField y.val) (Spec.map_preimage _).symm
    (X.fromSpecResidueField x.val) (Spec.map_preimage _).symm
    (g.SpecMap_residueFieldMap_fromSpecResidueField x.val).symm

/-- On zero-cycles localization to any field extension in characteristic
zero commutes with the proper pushforward. The extension may be infinite. -/
theorem pushforward_localize (z : Cycle X) :
    pushforward (map F g p) (localize F (g ≫ p) z) = localize F p (pushforward g z) := by
  have hom : (pushforward (map F g p)).comp (localize F (g ≫ p)) =
      (localize F p).comp (pushforward g) := by
    apply FreeAbelianGroup.lift_ext
    intro x
    change pushforward (map F g p) (localize F (g ≫ p) (point x)) =
      localize F p (pushforward g (point x))
    rw [localize_point, pushforward_point, map_nsmul, localize_point, pushforward_localizePoint]
  exact DFunLike.congr_fun hom z

end Cycles

end ConjectureEGeometry.ZeroCycles.LocalBaseChange
