import ConjectureEGeometry.WeilFieldPoints
import ConjectureEGeometry.WeilOpen

/-! # The universal Weil family and its affine lifting property

The tensor description of an affine test scheme gives existence and uniqueness
of lifts on charts. An affine refinement records which chart contains each
member of the cover.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ConjectureEGeometry.ProjectiveWeil
open WeilAffine WeilEvaluation SymmetricPowerCharts ZeroCycles
open ProjectiveQuotient (sections)
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K σ : Type u} [Field k] [Field K] [Algebra k K] {ι : Type u} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k K) {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)} [IsClosedImmersion i]
    {T S Y : Scheme.{u}}

abbrev OverHom {D E B : Scheme.{u}} (d : D ⟶ B) (e : E ⟶ B) := {m : D ⟶ E // m ≫ e = d}

def overComp {D E F B : Scheme.{u}} {d : D ⟶ B} {e : E ⟶ B} {f : F ⟶ B}
    (g : OverHom d e) (h : OverHom e f) : OverHom d f :=
  ⟨g.val ≫ h.val, by rw [Category.assoc,h.property,g.property]⟩

variable {s : S ⟶ Spec (.of k)} {t : T ⟶ Spec (.of k)} {y : Y ⟶ Spec (.of k)}

def extendOverHom (K : Type u) [Field K] [Algebra k K] (a : OverHom s t) :
    OverHom (extensionStructure K s) (extensionStructure K t) :=
  ⟨relativeMap K t a.val a.property, relativeMap_structure ..⟩

theorem extend_comp (a : OverHom s t) (l : OverHom t y) :
    extendOverHom K (overComp a l) = overComp (extendOverHom K a) (extendOverHom K l) := by
  apply Subtype.ext
  apply pullback.hom_ext
  · change relativeMap K _ _ _ ≫ extensionProjection K _ = (relativeMap K _ _ _ ≫ relativeMap K _ _ _) ≫ extensionProjection K _
    rw [relativeMap_projection,Category.assoc,relativeMap_projection,relativeMap_projection_assoc]
    rfl
  · change relativeMap K _ _ _ ≫ extensionStructure K _ = (relativeMap K _ _ _ ≫ relativeMap K _ _ _) ≫ extensionStructure K _
    rw [relativeMap_structure,Category.assoc,relativeMap_structure,relativeMap_structure]

def universalFamily (a : OverHom t (structureMap b p (i := i))) : OverHom (extensionStructure K t) p :=
  overComp (extendOverHom K a) ⟨evaluation b p,evaluation_over b p⟩

theorem universalFamily_natural (a : OverHom s t) (x : OverHom t (structureMap b p (i := i))) :
    universalFamily b p (overComp a x) = overComp (extendOverHom K a) (universalFamily b p x) := by
  unfold universalFamily
  rw [extend_comp]
  exact Subtype.ext (Category.assoc ..)

/-- The comparison on affine test schemes uses the actual pullback–tensor isomorphism. -/
def tensorForm {R : Type u} [CommRing R] [Algebra k R]
    (z : OverHom (extensionStructure K (scalarMap (k := k) R)) p) : SchemePoints p (K ⊗[k] R) :=
  ⟨(tensorSchemeIso (k := k) (K := K) R).hom ≫ z.val, by rw [Category.assoc,z.property]; exact tensorSchemeIso_snd⟩

theorem tensorForm_injective {R : Type u} [CommRing R] [Algebra k R] : Function.Injective (tensorForm p (k := k) (R := R)) :=
  fun _ _ h => Subtype.ext ((cancel_epi (tensorSchemeIso (k := k) (K := K) R).hom).mp (congrArg Subtype.val h))

theorem tensorForm_universalFamily {R : Type u} [CommRing R] [Algebra k R]
    (x : SchemePoints (structureMap b p (i := i)) R) :
    tensorForm p (universalFamily b p x) = family b p x := by
  have eq : (tensorSchemeIso (k := k) (K := K) R).hom ≫ (extendOverHom K x).val = tensorTest (K := K) x := by
    apply pullback.hom_ext
    · change (_ ≫ relativeMap K _ _ _) ≫ extensionProjection K _ = _
      rw [Category.assoc,relativeMap_projection]
      exact (pullback.lift_fst _ _ _).symm
    · change (_ ≫ relativeMap K _ _ _) ≫ extensionStructure K _ = _
      rw [Category.assoc,relativeMap_structure]
      exact (tensorSchemeIso_snd (k := k) (K := K) (R := R)).trans (tensorTest_snd (K := K) x).symm
  exact Subtype.ext ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ evaluation b p) eq))

theorem affine_uniqueness {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ Spec (.of k))
    (a c : OverHom q (structureMap b p (i := i))) {U V : ProjectiveChart i}
    (ha : Set.range a.val ⊆ Set.range (chartInclusion b p U))
    (hc : Set.range c.val ⊆ Set.range (chartInclusion b p V))
    (he : universalFamily b p a = universalFamily b p c) : a = c := by
  letI : Algebra k R := (Spec.preimage q).hom.toAlgebra
  have hq : q = scalarMap (k := k) R := (Spec.map_preimage q).symm
  revert a c ha hc he
  rw [hq]
  intro a c ha hc he
  obtain ⟨f,rfl⟩ := exists_chartPoint_of_range b p U a ha
  obtain ⟨g,rfl⟩ := exists_chartPoint_of_range b p V c hc
  apply compare_chartPoints b p f g
  rw [← tensorForm_universalFamily,← tensorForm_universalFamily,he]

theorem affine_existence {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ Spec (.of k))
    (z : OverHom (extensionStructure K q) p) (U : ProjectiveChart i) (h : Set.range z.val ⊆ U.val) :
    ∃ x : OverHom q (structureMap b p (i := i)), universalFamily b p x = z := by
  letI : Algebra k R := (Spec.preimage q).hom.toAlgebra
  have hq : q = scalarMap (k := k) R := (Spec.map_preimage q).symm
  revert z h
  rw [hq]
  intro z h
  let a := tensorForm p z
  have hr : Set.range a.val ⊆ U.val := by rintro _ ⟨s,rfl⟩; exact h ⟨_,rfl⟩
  refine ⟨chartPoint b p U ((affinePoints b _).symm (liftFamily p U a hr)), tensorForm_injective p ?_⟩
  rw [tensorForm_universalFamily,family_chartPoint,Equiv.apply_symm_apply,chartFamily_liftFamily]

/-- Affine refinement of an open covering, remembering a containing open for every chart. -/
def refinedCover {J : Type u} (D : J → T.Opens) (hD : ∀ x : T, ∃ j, x ∈ D j) : T.OpenCover where
  I₀ := Σ j : J, { U : T.affineOpens // U.val ≤ D j }
  X j := Spec Γ(T,j.2.val.val)
  f j := j.2.val.property.fromSpec
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstanceAs (IsOpenImmersion (IsAffineOpen.fromSpec _))⟩
    obtain ⟨j,hj⟩ := hD x
    obtain ⟨U,hU,hx,hUD⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens hj
    exact ⟨⟨j,⟨⟨U,hU⟩,hUD⟩⟩,(hU.range_fromSpec.symm ▸ hx)⟩

theorem refinedCover_range {J : Type u} (D : J → T.Opens) (hD : ∀ x : T, ∃ j, x ∈ D j)
    (a : (refinedCover D hD).I₀) : Set.range ((refinedCover D hD).f a) ⊆ D a.1 := by
  change Set.range a.2.val.property.fromSpec ⊆ _
  rw [IsAffineOpen.range_fromSpec]; exact a.2.property

end
end ConjectureEGeometry.ProjectiveWeil
