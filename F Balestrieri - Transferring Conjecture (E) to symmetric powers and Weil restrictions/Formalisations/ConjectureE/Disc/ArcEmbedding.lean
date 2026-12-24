import ConjectureE.Disc.DiscArc
import ConjectureE.ZeroCycle.CollisionCycle
import ConjectureE.Disc.FormalDisc

/-! # Closed immersion of an arc over the parameter disc -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped PowerSeries
namespace ConjectureE.Disc
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] seriesScalars finite free

variable {F L : Type} [Field F] [Field L] [Algebra F L] [Module.Finite F L]

open PowerSeries in
theorem surjective_arc {A : Type} [CommRing A] [Algebra F⟦X⟧ A]
    (a : A →ₐ[F⟦X⟧] L⟦X⟧) (ha : Function.Surjective fun z => constantCoeff (a z)) :
    Function.Surjective a := by
  let I := IsLocalRing.maximalIdeal F⟦X⟧
  have hj : I ≤ Ideal.jacobson ⊥ :=
    (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).symm.le
  let N := LinearMap.range a.toLinearMap
  have le : (⊤ : Submodule F⟦X⟧ L⟦X⟧) ≤ N ⊔ I • ⊤ := by
    intro b _
    obtain ⟨z,hz⟩ := ha (constantCoeff b)
    change constantCoeff (a z) = constantCoeff b at hz
    have h : X ∣ b - a z := X_dvd_iff.mpr (by rw [map_sub, hz, sub_self])
    obtain ⟨u,hu⟩ := h
    refine Submodule.mem_sup.mpr ⟨a z,⟨z,rfl⟩,b - a z,?_,add_sub_cancel _ _⟩
    rw [hu, show (X : L⟦X⟧) * u = (X : F⟦X⟧) • u by
      rw [Algebra.smul_def, algebraMap_apply'', map_X]]
    have hX : (X : F⟦X⟧) ∈ I := by
      rw [show I = _ from maximal F]
      exact Ideal.subset_span rfl
    exact Submodule.smul_mem_smul hX (Submodule.mem_top)
  exact LinearMap.range_eq_top.mp (top_unique
    (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hj le))

theorem spec_surjective {A B : CommRingCat.{0}} (g : Spec B ⟶ Spec A) [IsClosedImmersion g] :
    Function.Surjective (Spec.preimage g).hom := by
  have h := (IsClosedImmersion.isAffine_surjective_of_isAffine g).2
  have eq : Spec.preimage g = (Scheme.ΓSpecIso A).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso B).hom := by
    rw [← Spec.map_preimage g, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc, Spec.preimage_map]
  rw [eq, CommRingCat.hom_comp, CommRingCat.hom_comp]
  exact ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).2.comp h).comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).2

abbrev origin (L : Type) [Field L] : Spec (.of L) ⟶ Spec (.of L⟦X⟧) :=
  Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff)

theorem closed_affine {A : CommRingCat.{0}} (p : Spec A ⟶ Spec (.of F⟦X⟧))
    (a : Spec (.of L⟦X⟧) ⟶ Spec A)
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap F⟦X⟧ L⟦X⟧)))
    [IsClosedImmersion (origin L ≫ a)] : IsClosedImmersion a := by
  letI : Algebra F⟦X⟧ A := (Spec.preimage p).hom.toAlgebra
  have he := congrArg Spec.preimage ha
  rw [Spec.preimage_comp,Spec.preimage_map] at he
  let b : A →ₐ[F⟦X⟧] L⟦X⟧ :=
    { (Spec.preimage a).hom with
      commutes' := fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x }
  have hb : Function.Surjective fun z => PowerSeries.constantCoeff (b z) := by
    have H := spec_surjective (origin L ≫ a)
    rw [Spec.preimage_comp, origin, Spec.preimage_map] at H
    exact H
  rw [← Spec.map_preimage a]
  exact IsClosedImmersion.spec_of_surjective _ (surjective_arc b hb)

/-- An arc whose closed point is embedded in the ambient scheme
over the disc is itself a closed immersion. -/
theorem closed_arc {Y : Scheme.{0}} (p : Y ⟶ Spec (.of F⟦X⟧)) [IsSeparated p]
    (a : Spec (.of L⟦X⟧) ⟶ Y)
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap F⟦X⟧ L⟦X⟧)))
    [IsClosedImmersion (origin L ≫ a)] : IsClosedImmersion a := by
  haveI : IsFinite (a ≫ p) := by
    rw [ha]
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  obtain ⟨A,u,hu,hx,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show a (IsLocalRing.closedPoint L⟦X⟧) ∈ (⊤ : Y.Opens) from trivial)
  have sub : Set.range a ⊆ Set.range u := by
    rintro _ ⟨x,rfl⟩
    apply Scheme.Hom.mem_opensRange.mp
    apply (Scheme.Hom.mem_preimage a).mp
    rw [Scheme.preimage_eq_top_of_closedPoint_mem a (Scheme.Hom.mem_opensRange.mpr hx)]
    trivial
  let b := IsOpenImmersion.lift u a sub
  have hb : b ≫ u = a := IsOpenImmersion.lift_fac _ _ _
  haveI : IsClosedImmersion ((origin L ≫ b) ≫ u) := by rw [Category.assoc,hb]; infer_instance
  haveI := IsClosedImmersion.of_comp (origin L ≫ b) u
  haveI := closed_affine (u ≫ p) b (by rw [← Category.assoc,hb,ha])
  refine (IsClosedImmersion.iff_isFinite_and_mono a).mpr ⟨IsFinite.of_comp a p,?_⟩
  rw [← hb]
  infer_instance

end
end ConjectureE.Disc
