import Transfer.BirationalRatios

/-! # The common denominator ideals of projective coordinates -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
open scoped Polynomial
namespace ConjectureE.Transfer.Birational
open GeometricModels.Modification ZeroCycle Family Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k K : Type} [Field k] [Field K]

open Scheme.IdealSheafData
open Scheme.BlowUpSequence

open TopologicalSpace CurveMap ChowFiniteOrder ProjectiveSpace

open scoped nonZeroDivisors
variable {ι : Type} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

/-- An integral presentation of coordinates on an affine chart. -/
theorem clear [Finite ι] (y : ι → X.functionField) (U : X.affineOpens) [Nonempty U.val] :
    ∃ (u : ι → Γ(X,U)) (d : X.functionField), d ≠ 0 ∧
      ∀ t, algebraMap _ X.functionField (u t) = d * y t := by
  haveI := functionField_isFractionRing_of_isAffineOpen X U.val U.property
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Γ(X,U))⁰ y
  choose u hu using hb
  refine ⟨u,algebraMap _ _ b.val,(IsLocalization.map_units X.functionField b).ne_zero,?_⟩
  intro t
  rw [← Algebra.smul_def]
  exact hu t

/-- Local integrality of a projective vector, expressed after pullback
to any given dominant cover of the base. -/
def Regular (y : ι → X.functionField) (f : Y ⟶ X) [IsDominant f] (x : Y) : Prop :=
  ∃ (v : ι → Y.presheaf.stalk x) (j : ι), v j = 1 ∧
    ∀ t, pull f (y t) = pull f (y j) * algebraMap _ Y.functionField (v t)

theorem regular_of_invertible (y : ι → X.functionField) (i : ι) (hi : y i = 1)
    (U : X.affineOpens) [Nonempty U.val] (u : ι → Γ(X,U)) (d : X.functionField)
    (hd : d ≠ 0) (hu : ∀ t, algebraMap _ X.functionField (u t) = d * y t)
    (J : X.IdealSheafData) (hJ : J.ideal U = Ideal.span (Set.range u))
    (f : Y ⟶ X) [IsDominant f] (hf : (J.comap f).IsInvertible)
    (x : Y) (hx : f x ∈ U.val) : Regular y f x := by
  let a := (X.presheaf.germ U.val (f x) hx).hom
  let b := (f.stalkMap x).hom
  let v := b ∘ a ∘ u
  obtain ⟨V,hV,c,-,hc⟩ := hf x
  have hs : Ideal.span (Set.range v) = Ideal.span {(Y.presheaf.germ V.val x hV) c} := by
    have e := stalkIdeal_comap J f x
    rw [stalkIdeal_eq_map_germ _ V hV,stalkIdeal_eq_map_germ _ U hx,hJ,hc,
      Ideal.map_span,Ideal.map_span,Ideal.map_span,Set.image_singleton,
      ← Set.range_comp,← Set.range_comp] at e
    exact e.symm
  apply integral_ratios v _ hs (algebraMap _ Y.functionField) (pull f ∘ y) i
    (by simp [hi]) (pull f d) ((map_ne_zero_iff _ (pull f).injective).mpr hd)
  intro t
  have e : algebraMap (X.presheaf.stalk (f x)) X.functionField (a (u t)) =
      d * y t := by
    let z : U.val := ⟨_,hx⟩
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf z
    haveI := functionField_isScalarTower X U.val z
    exact (IsScalarTower.algebraMap_apply Γ(X,U) (X.presheaf.stalk z.val)
      X.functionField (u t)).symm.trans (hu t)
  exact (pull_stalk f x _).symm.trans ((congrArg (pull f) e).trans (map_mul _ _ _))

/-- The nonzero common denominator ideal on an affine chart. -/
theorem chart_ideal [IsNoetherian X] [Finite ι] (y : ι → X.functionField)
    (i : ι) (hi : y i = 1) (U : X.affineOpens) [Nonempty U.val] :
    ∃ J : X.IdealSheafData, genericPoint X ∉ J.support ∧
      ∀ {V : Scheme.{0}} [AlgebraicGeometry.IsIntegral V] (f : V ⟶ X) [IsDominant f],
      (J.comap f).IsInvertible → ∀ x, f x ∈ U.val → Regular y f x := by
  obtain ⟨u,d,hd,hu⟩ := clear y U
  obtain ⟨J,hJ⟩ := affine_ideal U (Ideal.span (Set.range u))
  refine ⟨J,?_,fun {_} _ f _ => regular_of_invertible y i hi U u d hd hu J hJ f⟩
  have hη : genericPoint X ∈ U.val :=
    (genericPoint_spec X).mem_open_set_iff U.val.isOpen |>.mpr (by simpa using ‹Nonempty U.val›)
  rw [mem_support_iff_stalkIdeal_le_maximalIdeal,stalkIdeal_eq_map_germ _ U hη,hJ]
  intro e
  have hm := e (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i)))
  exact (show ¬IsUnit (algebraMap _ X.functionField (u i)) from hm)
    (by rw [hu,hi,mul_one]; exact isUnit_iff_ne_zero.mpr hd)

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] in
theorem Universal.surjective {f : Y ⟶ X} (H : Universal f) : Surjective f := by
  constructor
  intro x
  obtain ⟨y,hy⟩ := H.lift _ (X.fromSpecResidueField x)
  exact ⟨y (IsLocalRing.closedPoint (X.residueField x)),by
    rw [← Scheme.Hom.comp_apply,hy]; exact X.fromSpecResidueField_apply _ _⟩

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] in
theorem Universal.dominant {f : Y ⟶ X} (H : Universal f) : IsDominant f :=
  ⟨H.surjective.surj.denseRange⟩

/-- All local rings of a single smooth modification suffice to represent
a projective rational map by vectors with some unit entry. -/
theorem regularize [CharZero k] [Finite ι] (p : X ⟶ SheafLift.space k) (hp : Variety p)
    (y : ι → X.functionField) (i : ι) (hi : y i = 1) :
    ∃ (V : Scheme.{0}) (f : V ⟶ X) (hv : Variety (f ≫ p)) (hf : Universal f),
      letI := hv.integral
      letI := hf.dominant
      ∀ x, Regular y f x := by
  haveI := hp.proper
  haveI := p.isNoetherian_of_field
  have hc (z : X) : ∃ U : X.affineOpens, z ∈ U.val := by
    obtain ⟨_,⟨U,hU,rfl⟩,hz,-⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
    exact ⟨⟨U,hU⟩,hz⟩
  choose U hU using hc
  haveI (z : X) : Nonempty (U z).val := ⟨⟨_,hU z⟩⟩
  choose J hJ hj using fun z => chart_ideal y i hi (U z)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun z => ((U z).val : Set X))
    (fun z => (U z).val.isOpen) (fun z _ => Set.mem_iUnion.mpr ⟨z,hU z⟩)
  obtain ⟨V,f,hv,hf,h⟩ := simultaneous p hp J _ hJ s
  haveI := hv.integral
  haveI := hf.dominant
  refine ⟨V,f,hv,hf,fun x => ?_⟩
  obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (f x)))
  exact hj z f (h z hz) x hx

end
end ConjectureE.Transfer.Birational
