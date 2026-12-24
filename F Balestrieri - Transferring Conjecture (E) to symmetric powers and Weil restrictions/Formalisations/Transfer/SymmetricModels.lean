import Transfer.Targets
import Transfer.SymmetricSingle
import ConjectureE.Core.DimensionZero
import ConjectureE.BrauerGeometry.TraceStableExtension

/-! # Birational models of the full symmetric quotient

Starting with a common open in the entire quotient, intersect it with
the configuration open. When X is a point, the whole quotient is a point even
though the configuration open may be empty.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer
open ZeroCycle GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k}

theorem CommonOpen.restrict_left {V : Scheme.{0}} [IrreducibleSpace X] [Nonempty V]
    (C : CommonOpen p q) (f : V ⟶ X) [IsOpenImmersion f] :
    CommonOpen (f ≫ p) q := by
  obtain ⟨U,hU,j,i,hj,hi,h⟩ := C
  obtain ⟨_,⟨a,rfl⟩,v,hv⟩ :=
    (j.isOpenMap.isOpen_range.dense (Set.range_nonempty j)).inter_open_nonempty
      _ f.isOpenMap.isOpen_range (Set.range_nonempty f)
  obtain ⟨z,_⟩ := Scheme.Pullback.exists_preimage_pullback a v hv.symm
  refine ⟨pullback f j,⟨z⟩,pullback.fst f j,pullback.snd f j ≫ i,
    inferInstance,inferInstance,?_⟩
  rw [← Category.assoc,pullback.condition,Category.assoc,h,Category.assoc]

variable [NumberField k] {m : ℕ} {σ : Type}
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]

local notation "G" => (Set.univ : Set (Equiv.Perm (Fin m)))
local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "C" => configurationStructure p (i := i) (Fin m)
local notation "Q" => quotientStructure p (i := i) G

theorem nontrivial_of_positive (dim : 1 ≤ topologicalKrullDim X) : Nontrivial X := by
  by_contra! h
  haveI : DiscreteTopology X := inferInstance
  have le := dim.trans (topologicalKrullDim_zero_of_discreteTopology X)
  norm_num at le

/-- The diagonal exclusion removes no points in the singleton case. -/
theorem singleton_nonempty (hp : Variety p) :
    Nonempty (globalConfiguration p (i := i) (Fin 1)).toScheme := by
  let x := (hp.nonempty p).some
  let a := X.fromSpecResidueField x
  let A := ConjectureE.Symmetric.Atlas.ordered_product p (i := i) (ι := Fin 1)
  let u := A.lift (a ≫ p) (fun _ => a) (fun _ => rfl)
  let z := IsLocalRing.closedPoint (X.residueField x)
  refine ⟨⟨_,(ConjectureE.Symmetric.Atlas.ordered_hit p u z).mpr ?_⟩⟩
  exact fun _ _ _ => Subsingleton.elim _ _

theorem configuration_nonempty_of_positive (hp : Variety p) (dim : 1 ≤ topologicalKrullDim X)
    (hm : 1 ≤ m) : Nonempty (W).toScheme := by
  by_cases h : 2 ≤ m
  · haveI := nontrivial_of_positive dim
    exact ordered_nonempty hp h
  have : m = 1 := by omega
  subst m
  exact singleton_nonempty hp

/-- The two formulations of the common-open condition are equivalent
for any positive m when X has positive dimension. -/
theorem common_quotient_iff (hp : Variety p) (dim : 1 ≤ topologicalKrullDim X)
    (hm : 1 ≤ m) : CommonOpen Q q ↔ CommonOpen C q := by
  constructor
  · haveI := BrauerGeometry.Quotient.integral p i m hp
    haveI := GeometricallyIntegral.isIntegral_of_subsingleton (Q)
    haveI := configuration_nonempty_of_positive (i := i) hp dim hm
    exact fun h => h.restrict_left (W).ι
  rintro ⟨U,hU,j,a,hj,ha,h⟩
  exact ⟨U,hU,j ≫ (W).ι,a,inferInstance,ha,(Category.assoc ..).trans h⟩

theorem common_singleton (hp : Variety p)
    (h : CommonOpen (configurationStructure p (i := i) (Fin 1)) q) :
    CommonOpen p q := by
  haveI := hp.proper p
  have hw := singleton_nonempty (i := i) hp
  obtain ⟨M⟩ := BrauerGeometry.Incidence.nonempty p i (0 : Fin 1) hp hw BrauerGeometry.Resolution.strong
  obtain ⟨hs,ht,⟨D⟩⟩ := positive_configuration M hp hw
  haveI := Symmetric.single_projection D
  haveI := Symmetric.single_configuration D
  obtain ⟨U,hU,j,a,hj,ha,h⟩ := h
  refine ⟨U,hU,j ≫ inv D.q ≫ D.j ≫ D.π 0,a,inferInstance,ha,?_⟩
  rw [Category.assoc,Category.assoc,Category.assoc,D.product.over,← D.over,
    IsIso.inv_hom_id_assoc,h]

/-- A zero-dimensional geometrically integral proper variety over k is Spec k. -/
theorem point_of_dimension (hp : Variety p) (dim : ¬ 1 ≤ topologicalKrullDim X) :
    IsIso p := by
  haveI := hp.integral p
  haveI := hp.smooth
  haveI := hp.proper p
  haveI := hp.geometricallyIntegral
  obtain ⟨d,hd⟩ := SmoothDimension.global_dimension p
  rw [SmoothDimension.field_dimension (n := d) p] at dim
  have hd0 : d = 0 := by
    have h : ¬ 1 ≤ d := by exact_mod_cast dim
    omega
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : IsLocallyArtinian X := .of_topologicalKrullDim_le_zero (by
    rw [SmoothDimension.field_dimension (n := d) p,hd0,Nat.cast_zero])
  haveI : Subsingleton X := subsingleton_of_preconnected_totallyDisconnected
  haveI := LocallyQuasiFinite.of_injective (f := p) (Function.injective_of_subsingleton _)
  haveI := IsFinite.of_isProper_of_locallyQuasiFinite p
  exact finite_geometricallyIntegral_iso p

/-- The ordered power of a point is a point. The quotient map is surjective,
and the quotient is reduced, so its rational point is an isomorphism. -/
theorem quotient_of_point (hp : Variety p) [IsIso p] : IsIso Q := by
  let A := ConjectureE.Symmetric.Atlas.ordered_product p (i := i) (ι := Fin m)
  let t := quotientStructure p (i := i) (∅ : Set (Equiv.Perm (Fin m)))
  let f := A.lift (𝟙 _) (fun _ => inv p) (fun _ => IsIso.inv_hom_id p)
  have hf : f ≫ t = 𝟙 _ := A.lift_over ..
  have ht : t ≫ f = 𝟙 _ := by
    apply A.ext
    · rw [Category.assoc,hf,Category.comp_id,Category.id_comp]
    intro a
    apply (cancel_mono p).mp
    rw [Category.assoc,Category.assoc,A.over,Category.assoc,hf,Category.comp_id,Category.id_comp,A.over]
  haveI : IsIso f := ⟨t,hf,ht⟩
  let u := ConjectureE.Symmetric.Atlas.unordered p (i := i) (Fin m)
  haveI : Surjective u := ConjectureE.Symmetric.Atlas.unordered_surjective p
  let g := f ≫ u
  have hg : g ≫ Q = 𝟙 _ := by
    rw [show g = f ≫ u from rfl,Category.assoc,show u ≫ Q = t from forgetGlobal_over p _]
    exact hf
  haveI : Surjective g := inferInstanceAs (Surjective (f ≫ u))
  haveI : Subsingleton (globalQuotient p (i := i) G) := g.surjective.subsingleton
  haveI := BrauerGeometry.Quotient.integral p i m hp
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton (Q)
  haveI : IsIso (g ≫ Q) := by rw [hg]; infer_instance
  haveI := IsClosedImmersion.of_comp g (Q)
  haveI := isIso_of_isClosedImmersion_of_surjective g
  exact IsIso.of_isIso_comp_left g (Q)

/-- A positive symmetric power either has a model birational to X itself
or can be studied on the nonempty configuration open in positive dimension. -/
theorem SymmetricModel.cases (h : SymmetricModel p m q) (hp : Variety p) :
    CommonOpen p q ∨ (2 ≤ m ∧ 1 ≤ topologicalKrullDim X ∧
      ∃ (d : ℕ) (j : X ⟶ Proj (projGrading k d)) (_ : IsClosedImmersion j),
        j ≫ projectiveStructure k d = p ∧
        CommonOpen (configurationStructure p (i := j) (Fin m)) q) := by
  rcases h with ⟨_,h⟩ | ⟨hm,d,j,hj,hjp,h⟩
  · exact .inl h
  by_cases dim : 1 ≤ topologicalKrullDim X
  · exact .inr ⟨hm,dim,d,j,hj,hjp,(common_quotient_iff hp dim (by omega : 1 ≤ m)).mp h⟩
  haveI := point_of_dimension hp dim
  haveI := quotient_of_point (i := j) (m := m) hp
  obtain ⟨U,hU,a,b,ha,hb,e⟩ := h
  exact .inl ⟨U,hU,a ≫ quotientStructure p (i := j) G ≫ inv p,b,inferInstance,hb,
    by rw [Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id,e]⟩

end
end ConjectureE.Transfer
