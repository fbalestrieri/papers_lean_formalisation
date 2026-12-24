import ConjectureEGeometry.ProjectiveSupport

/-! # Recovery of a projective zero-cycle over an extension

The evaluation of the global marked fibre is a closed subscheme of the scalar
extension of the original projective variety. Its fundamental cycle is the
input reduced cycle with coefficient one at each closed point.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.ProjectiveQuotient
open AffineSymmetricPower SymmetricPowerCharts ZeroCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u

/-- A morphism over a field sends closed points of a locally finite type source
to closed points when the target is separated over that field. -/
def closedImageOverField {k : Type u} [Field k] {S T : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated t]
    (f : S ⟶ T) (over : f ≫ t = s) (x : ClosedPoint S) : ClosedPoint T := by
  let g := S.fromSpecResidueField x.val ≫ f
  haveI : IsFinite (g ≫ t) := by
    change IsFinite ((S.fromSpecResidueField x.val ≫ f) ≫ t)
    rw [Category.assoc, over, ← Spec.map_preimage (S.fromSpecResidueField x.val ≫ s)]
    exact (IsFinite.SpecMap_iff _).mpr (baseFieldMap_finite s x)
  letI : IsFinite g := IsFinite.of_comp g t
  exact ⟨f x.val, by
    have hc := g.isClosedMap {IsLocalRing.closedPoint (S.residueField x.val)}
      (IsLocalRing.isClosed_singleton_closedPoint _)
    simpa only [Set.image_singleton, g, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using hc⟩

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
  {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
  (K : Type u) [Field K] [CharZero k] [CharZero K] [Algebra k K] [LocallyOfFiniteType p]
  (U : ProjectiveChart i) (z : Finset (MaximalSpectrum (BaseChange k K (sections p U))))
  (j : Fin (cycleDegree (C := BaseChange k K (sections p U)) K z))
local notation "Rᵤ" => sections p U
attribute [local instance] pointScalars markedAlgebra finiteCycleFibre cycleFibreClosed
local notation "F" => geometricFibre (k := k) (A := Rᵤ) (L := K) j

abbrev projectiveFibreImmersion := cycleFibreImmersion K z j ≫ scalarChart p K U

omit [CharZero k] in
@[reassoc] theorem projectiveFibre_over :
    projectiveFibreImmersion p K U z j ≫ extensionStructure K p =
      Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
  change (_ ≫ pullback.lift _ _ _) ≫ pullback.snd _ _ = _
  rw [Category.assoc, pullback.lift_snd, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (incidenceRestriction K z j).comp_algebraMap)

omit [CharZero k] in
theorem globalFibreIso_scalar :
    (globalFibreIso p K U z j).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
  dsimp only [globalFibreIso, globalPointOfCycle, Iso.trans_inv, Iso.symm_inv]
  rw [Category.assoc, IsPullback.isoPullback_hom_fst]
  exact cycleFibrePullbackIso_field K z j

omit [CharZero k] in
theorem globalFibreIso_projective_evaluation :
    projectiveFibreImmersion p K U z j ≫ extensionProjection K p =
    (globalFibreIso p K U z j).inv ≫ pullback.snd _ _ ≫ evaluation p j := by
  rw [globalFibreIso_evaluation]
  change (_ ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullback.lift_fst]

variable [IsSeparated p]
local instance separatedExtension : IsSeparated (extensionStructure K p) :=
  inferInstanceAs (IsSeparated (pullback.snd p (fieldExtensionMap K)))

instance projectiveFibreClosed : IsClosedImmersion (projectiveFibreImmersion p K U z j) := by
  haveI : IsFinite (projectiveFibreImmersion p K U z j ≫ extensionStructure K p) := by
    rw [projectiveFibre_over]
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  rw [IsClosedImmersion.iff_isFinite_and_mono]
  exact ⟨IsFinite.of_comp _ (extensionStructure K p),inferInstance⟩

private instance scalarChartBase_lft : LocallyOfFiniteType (scalarChartBase p K U) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

abbrev chartClosedPoint := closedImageOverField (scalarChartBase p K U) (extensionStructure K p)
  (scalarChart p K U) (pullback.lift_snd ..)

theorem projectiveFibreCycle_eq :
    PrincipalDegree.fibreCycle K F (projectiveFibreImmersion p K U z j) =
      ∑ x : z, point (chartClosedPoint p K U (affineClosedPoint x.val)) := by
  let f := FreeAbelianGroup.map (chartClosedPoint p K U)
  have he : f (PrincipalDegree.fibreCycle K F (cycleFibreImmersion K z j)) =
      PrincipalDegree.fibreCycle K F (projectiveFibreImmersion p K U z j) := by
    simp only [PrincipalDegree.fibreCycle, map_sum, map_nsmul, point, f, FreeAbelianGroup.map_of_apply]
    rfl
  rw [← he, incidenceFibreCycle_eq K z j, map_sum]
  rfl

/-- The projective cycle recovered on the marked fibre has degree equal to
the cardinality of its geometric support, with residue degrees included. -/
theorem degree_projectiveFibreCycle :
    degree (extensionStructure K p) (PrincipalDegree.fibreCycle K F (projectiveFibreImmersion p K U z j)) =
      (cycleDegree (C := BaseChange k K (sections p U)) K z : ℤ) := by
  rw [PrincipalDegree.degree_fibreCycle K F _ _ (projectiveFibre_over p K U z j)]
  obtain ⟨e,_⟩ := exists_supportEquiv K z j
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  rfl

/-- Starting with the projective cycle itself, choose a chart and obtain the
original formal sum by evaluating the marked fibre, for every choice of mark. -/
theorem exists_projectiveFibreCycle (Z : Finset (ClosedPoint (scalarExtension K p))) :
    ∃ (V : ProjectiveChart i) (a : Finset (MaximalSpectrum (BaseChange k K (sections p V)))),
      (∀ j : Fin (cycleDegree (C := BaseChange k K (sections p V)) K a),
        PrincipalDegree.fibreCycle K (geometricFibre (k := k) (A := sections p V) (L := K) j)
          (projectiveFibreImmersion p K V a j) = ∑ x ∈ Z, point x) ∧
      (∀ x : ClosedPoint (scalarExtension K p), x ∈ Z ↔
        ∃ v ∈ a, chartClosedPoint p K V (affineClosedPoint v) = x) := by
  classical
  obtain ⟨V,a,ha⟩ := exists_chart_maximal_support p K (i := i) Z
  let c (v : MaximalSpectrum (BaseChange k K (sections p V))) := chartClosedPoint p K V (affineClosedPoint v)
  have hc : Function.Injective c := fun x y h => MaximalSpectrum.toPrimeSpectrum_injective
    ((scalarChart p K V).isOpenEmbedding.injective (congrArg Subtype.val h))
  have eq : a.image c = Z := by
    ext x
    constructor
    · rintro hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      have m : (c v).val ∈ (fun v : ClosedPoint (scalarExtension K p) => v.val) '' (Z : Set _) :=
        ha ▸ ⟨v,hv,rfl⟩
      obtain ⟨w,hw,he⟩ := m
      exact (Subtype.ext he : w = c v) ▸ hw
    · intro hx
      have m : x.val ∈ (fun v : MaximalSpectrum (BaseChange k K (sections p V)) =>
          scalarChart p K V v.toPrimeSpectrum) '' (a : Set _) := ha ▸ ⟨x,hx,rfl⟩
      obtain ⟨v,hv,he⟩ := m
      exact Finset.mem_image.mpr ⟨v,hv,Subtype.ext he⟩
  refine ⟨V,a,fun j => ?_,fun x => ?_⟩
  · rw [projectiveFibreCycle_eq, ← eq, Finset.sum_image (fun _ _ _ _ h => hc h)]
    exact Finset.sum_coe_sort a (fun x => point (c x))
  · rw [← eq, Finset.mem_image]

/-- A nonempty reduced projective cycle of degree m is realized on the
configuration open with exactly m labels. The base point and the fibre are
over the original extension field K, with all residue fields retained. -/
theorem realizes_nonempty_projectiveCycle (Z : Finset (ClosedPoint (scalarExtension K p))) (hZ : Z.Nonempty) :
    ∃ (V : ProjectiveChart i) (a : Finset (MaximalSpectrum (BaseChange k K (sections p V)))),
      (cycleDegree (C := BaseChange k K (sections p V)) K a : ℤ) = degree (extensionStructure K p) (∑ x ∈ Z, point x) ∧
      ∃ j : Fin (cycleDegree (C := BaseChange k K (sections p V)) K a),
        PrincipalDegree.fibreCycle K (geometricFibre (k := k) (A := sections p V) (L := K) j)
          (projectiveFibreImmersion p K V a j) = ∑ x ∈ Z, point x := by
  classical
  obtain ⟨V,a,cycles,hs⟩ := exists_projectiveFibreCycle p K (i := i) Z
  obtain ⟨x,hx⟩ := hZ
  obtain ⟨v,hv,_⟩ := (hs x).mp hx
  have pos : 0 < cycleDegree (C := BaseChange k K (sections p V)) K a := by
    unfold cycleDegree
    apply Finset.sum_pos'
    · exact fun _ _ => Nat.zero_le _
    · exact ⟨⟨v,hv⟩, Finset.mem_univ _, Module.finrank_pos⟩
  let j : Fin (cycleDegree (C := BaseChange k K (sections p V)) K a) := ⟨0,pos⟩
  exact ⟨V,a,(degree_projectiveFibreCycle p K V a j).symm.trans (congrArg _ (cycles j)), j,cycles j⟩

end
end ConjectureEGeometry.ProjectiveQuotient
