import ConjectureE.Disc.ArcGeneric

/-! # An infinite family of arcs through a closed point of a smooth variety -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped PowerSeries
namespace ConjectureE.Disc
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] seriesScalars finite free genericAlgebra genericSeriesScalars genericFieldScalars
  genericFinite genericPushout

variable {F L : Type} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    {X : Scheme.{0}} (p : X ⟶ Spec (.of F)) (u : Spec (.of L) ⟶ X)

omit [Module.Finite F L] [Algebra F L] in
theorem not_open_point [AlgebraicGeometry.IsIntegral X] [Nontrivial X] [IsClosedImmersion u] :
    ¬ IsOpenImmersion u := by
  intro hu
  have hd := u.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty u)
  have onto : Function.Surjective u := Set.range_eq_univ.mp
    (u.isClosedEmbedding.isClosed_range.closure_eq.symm.trans hd.closure_eq)
  exact not_subsingleton X (Function.Surjective.subsingleton onto)

theorem arcs_in_chart [CharZero F] [Smooth p] [AlgebraicGeometry.IsIntegral X] [Nontrivial X]
    [IsClosedImmersion u] (hu : u ≫ p = base F L)
    {A : CommRingCat.{0}} (j : Spec A ⟶ X) [IsOpenImmersion j]
    (w : Spec (.of L) ⟶ Spec A) (hw : w ≫ j = u) :
    ∃ a : L → Arc p u, Function.Injective (fun c => (a c).generic) := by
  haveI : Nonempty (Spec A) := ⟨w (IsLocalRing.closedPoint L)⟩
  haveI : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion j)
  letI : Algebra F A := (Spec.preimage (j ≫ p)).hom.toAlgebra
  haveI : Algebra.Smooth F A := by
    apply RingHom.smooth_algebraMap.mp
    change (Spec.preimage (j ≫ p)).hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := Spec.preimage (j ≫ p))).mp
    rw [Spec.map_preimage]
    infer_instance
  haveI := Algebra.FiniteType.isNoetherianRing F A
  haveI : IsClosedImmersion (w ≫ j) := by rw [hw]; infer_instance
  haveI := IsClosedImmersion.of_comp w j
  have eq := congrArg Spec.preimage
    (show w ≫ j ≫ p = base F L by rw [← Category.assoc,hw,hu])
  rw [Spec.preimage_comp,base,Spec.preimage_map] at eq
  let x : A →ₐ[F] L :=
    { (Spec.preimage w).hom with
      commutes' := fun b => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) b }
  have ne : ¬ Function.Injective x := by
    intro hi
    haveI : IsIso (Spec.preimage w) := (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨hi,spec_surjective w⟩
    haveI : IsIso w := by rw [← Spec.map_preimage w]; infer_instance
    apply not_open_point u
    rw [← hw]
    infer_instance
  obtain ⟨t⟩ := tangent x (spec_surjective w) ne
  obtain ⟨b,hb,hc⟩ := t.many
  let v (c : L) := Spec.map (CommRingCat.ofHom (b c).toRingHom)
  have over (c : L) : (v c ≫ j) ≫ p = base F L⟦X⟧ := by
    rw [Category.assoc, ← Spec.map_preimage (j ≫ p), show v c = _ from rfl, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => (b c).commutes r))
  have center (c : L) : origin L ≫ (v c ≫ j) = u := by
    rw [← Category.assoc,← hw]
    apply congrArg (· ≫ j)
    rw [origin, show v c = _ from rfl, ← Spec.map_comp, ← Spec.map_preimage w]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (hc c)))
  let a : L → Arc p u := fun c => ⟨v c ≫ j, over c, center c⟩
  refine ⟨a, fun c d hcd => hb ?_⟩
  have he := congrArg (· ≫ projection (Generic F) p) hcd
  dsimp only at he
  rw [Arc.generic_fst, Arc.generic_fst] at he
  change η L ≫ v c ≫ j = η L ≫ v d ≫ j at he
  rw [← Category.assoc, ← Category.assoc, cancel_mono] at he
  simp only [v,η,base, ← Spec.map_comp] at he
  apply AlgHom.ext
  intro z
  exact IsFractionRing.injective L⟦X⟧ (Generic L)
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) z)

theorem arcs [CharZero F] [Smooth p] [AlgebraicGeometry.IsIntegral X] [Nontrivial X]
    [IsClosedImmersion u] (hu : u ≫ p = base F L) :
    ∃ a : L → Arc p u, Function.Injective (fun c => (a c).generic) := by
  obtain ⟨A,j,hj,hx,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show u (IsLocalRing.closedPoint L) ∈ (⊤ : X.Opens) from trivial)
  have sub : Set.range u ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint L)]
    exact hx
  exact arcs_in_chart p u hu j (IsOpenImmersion.lift j u sub) (IsOpenImmersion.lift_fac _ _ _)

end
end ConjectureE.Disc
