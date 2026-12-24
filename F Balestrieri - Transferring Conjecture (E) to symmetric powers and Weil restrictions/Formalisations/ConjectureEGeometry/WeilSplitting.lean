import ConjectureEGeometry.WeilDescent

/-! # Splitting the coefficient extension over an algebraically closed field

After extension to a splitting field, every parameter scheme has one copy
in its tensor fibre for each field factor, also over nonreduced parameters.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureEGeometry.ProjectiveWeil
open WeilAffine ZeroCycles
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    {J : Type u} (e : L ⊗[k] K ≃ₐ[L] (J → L))

/-- The factor indexed by every maximal ideal is precisely L over an algebraically closed coefficient field. -/
def splitting [CharZero k] [Module.Finite k K] [IsAlgClosed L] :
    L ⊗[k] K ≃ₐ[L] (Localization.Factor k L K → L) := by
  let ν (j : Localization.Factor k L K) : Localization.FactorField k L K j ≃ₐ[L] L :=
    (AlgEquiv.ofBijective (Algebra.ofId L _) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  exact (Localization.tensorEquiv k L K).trans (AlgEquiv.piCongrRight ν)

abbrev splitProjection := extensionProjection K (scalarMap (k := k) L)
abbrev splitStructure := extensionStructure K (scalarMap (k := k) L)

private def slice (j : J) : L ⊗[k] K →ₐ[L] L := (Pi.evalAlgHom L (fun _ : J => L) j).comp e.toAlgHom

def summand (j : J) : Spec (.of L) ⟶ scalarExtension K (scalarMap (k := k) L) :=
  Spec.map (CommRingCat.ofHom (slice e j).toRingHom) ≫ (pullbackSpecIso k L K).inv

@[reassoc] theorem summand_projection (j : J) : summand e j ≫ splitProjection = 𝟙 _ := by
  change (_ ≫ (pullbackSpecIso k L K).inv) ≫ pullback.fst _ _ = _
  erw [Category.assoc,pullbackSpecIso_inv_fst',← Spec.map_comp]
  exact (congrArg Spec.map (CommRingCat.hom_ext (slice e j).comp_algebraMap)).trans (Spec.map_id _)

abbrev rho (j : J) := summand e j ≫ splitStructure

private def coefficientCofan := Cofan.mk (scalarExtension K (scalarMap (k := k) L)) (summand e)

private def coefficientColimit [Finite J] : IsColimit (coefficientCofan e) := by
  apply Nonempty.some
  apply (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).mpr
  let f := CommRingCat.ofHom e.toRingHom
  haveI : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr e.bijective
  have eq : Sigma.desc (summand e) = sigmaSpec (fun _ : J => CommRingCat.of L) ≫ Spec.map f ≫ (pullbackSpecIso k L K).inv := by
    apply Sigma.hom_ext
    intro j
    rw [Sigma.ι_desc,ι_sigmaSpec_assoc,← Spec.map_comp_assoc]
    rfl
  change IsIso (Sigma.desc (summand e))
  rw [eq]; infer_instance

variable {T : Scheme.{u}} (t : T ⟶ Spec (.of L))

private abbrev leftSquare := LocalBaseChange.map K t (scalarMap (k := k) L)

/-- Inclusion of the j-th copy of a parameter T into its extended scheme. -/
def component (j : J) : T ⟶ scalarExtension K (t ≫ scalarMap (k := k) L) :=
  pullback.lift (𝟙 _) (t ≫ rho e j) (by
    erw [Category.id_comp, Category.assoc, Category.assoc, ← (pullback.condition (f := scalarMap (k := k) L) (g := scalarMap (k := k) K))]
    erw [← Category.assoc (summand e j), summand_projection, Category.id_comp])

@[reassoc] theorem component_projection (j : J) : component e t j ≫ extensionProjection K _ = 𝟙 _ := pullback.lift_fst ..
@[reassoc] theorem component_structure (j : J) : component e t j ≫ extensionStructure K _ = t ≫ rho e j := pullback.lift_snd ..

private theorem component_square (j : J) : component e t j ≫ leftSquare (K := K) (k := k) t = t ≫ summand e j := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ splitProjection = _
    erw [Category.assoc,LocalBaseChange.map_projection,component_projection_assoc,Category.assoc,summand_projection,Category.comp_id]
  · change (_ ≫ _) ≫ splitStructure = _
    rw [Category.assoc,LocalBaseChange.map_structure,component_structure,Category.assoc]
    rfl

def componentCofan := Cofan.mk (scalarExtension K (t ≫ scalarMap (k := k) L)) (component e t)

/-- Scalar extension in the split case is the disjoint union of the copies of T. -/
def componentColimit [Finite J] : IsColimit (componentCofan e t) := by
  let H := FinitaryPreExtensive.isUniversal_finiteCoproducts (coefficientColimit e)
  exact (H.nonempty_isColimit_of_isPullback_left (fun _ => 𝟙 _) splitProjection t
    (fun _ => 𝟙 _) (fun _ => t) (fun _ => (IsPullback.id_vert t).flip)
    (LocalBaseChange.isPullback_map K t (scalarMap (k := k) L)).flip
    (componentCofan e t) (Iso.refl _) (summand_projection e)
    (fun j => by simpa only [Iso.refl_hom, Category.id_comp] using component_projection e t j)
    (fun j => by simpa only [Iso.refl_hom, Category.id_comp] using component_square e t j)).some

end
end ConjectureEGeometry.ProjectiveWeil
