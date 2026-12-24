import ConjectureEGeometry.GlobalTransfer
import ConjectureEGeometry.IncidenceClosure

/-! # Closed incidence over the global configuration open

On a discriminant chart the coordinate of the marked point and the underlying
configuration determine any morphism to the incidence, including morphisms
from nonreduced schemes. Zariski descent of this uniqueness proves the global
graph is a monomorphism; finiteness of the projection then makes it closed.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.ProjectiveQuotient
open AffineSymmetricPower SymmetricPowerCharts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
  {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
  {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (U : ProjectiveChart i) (a : sections p U)
attribute [local instance] markedAlgebra markedScalars
local notation "Rᵤ" => sections p U
local notation "D" => invariantRing k Rᵤ ι
local notation "Rδ" => discriminantOpen (k := k) (ι := ι) a
local notation "M" => markedRing k Rᵤ ι j
local notation "W" => globalConfiguration p (i := i) ι
local notation "π" => projection p (i := i) j
abbrev discriminantChart (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Spec.map (CommRingCat.ofHom (algebraMap (invariantRing k Rᵤ ι) (discriminantOpen (k := k) (ι := ι) a))) ≫
    unorderedChart p U ι

abbrev markedDiscriminantChart :=
  (discriminantPullbackIso (k := k) j a).inv ≫ pullback.snd _ _ ≫ chartInclusion p (stabilizer j) U

theorem discriminantChart_square : IsPullback (discriminantProjection (k := k) j a)
    (markedDiscriminantChart p j U a) (discriminantChart p U a ι) π := by
  let e := (discriminantPullbackIso (k := k) j a).symm
  have sq : IsPullback (discriminantProjection (k := k) j a) (e.hom ≫ pullback.snd _ _)
      (Spec.map (CommRingCat.ofHom (algebraMap D Rδ))) (markedProjection k Rᵤ ι j) := by
    refine IsPullback.of_iso_pullback ?_ e (discriminantPullbackIso_projection j a) rfl
    constructor
    rw [← discriminantPullbackIso_projection j a, Category.assoc, pullback.condition, Category.assoc]
    rfl
  simpa only [markedDiscriminantChart, Category.assoc] using sq.paste_vert (unorderedChart_square p U j)

@[reassoc] theorem markedDiscriminant_evaluation :
    markedDiscriminantChart p j U a ≫ evaluation p j =
      Spec.map (CommRingCat.ofHom (coordinateOnMarked (k := k) (A := Rᵤ) (ι := ι) j Rδ).toRingHom) ≫
        (chart_affine U).fromSpec := by
  simp only [markedDiscriminantChart, Category.assoc, chart_evaluation]
  change (discriminantPullbackIso (k := k) j a).inv ≫ pullback.snd _ _ ≫
    markedPointMap k Rᵤ ι j ≫ _ = _
  have h : (discriminantPullbackIso (k := k) j a).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        M →ₐ[D] TensorProduct D Rδ M).toRingHom) := pullbackSpecIso_inv_snd D Rδ M
  rw [← Category.assoc, h, ← Category.assoc, markedPointMap, ← Spec.map_comp]
  rfl

theorem markedDiscriminant_ext {T : Scheme.{u}} {f g : T ⟶ _}
    (h₁ : f ≫ discriminantProjection (k := k) j a = g ≫ discriminantProjection (k := k) j a)
    (h₂ : f ≫ markedDiscriminantChart p j U a ≫ evaluation p j =
      g ≫ markedDiscriminantChart p j U a ≫ evaluation p j) : f = g := by
  let graph := incidenceInProduct (k := k) (A := Rᵤ) j Rδ
  letI : IsClosedImmersion graph := discriminantIncidenceInProduct_isClosedImmersion j a
  apply (cancel_mono graph).mp
  apply pullback.hom_ext
  · have hf : graph ≫ pullback.fst _ _ = discriminantProjection (k := k) j a :=
      incidenceInProduct_fst (k := k) (A := Rᵤ) j Rδ
    simpa only [Category.assoc f, Category.assoc g, hf] using h₁
  · rw [markedDiscriminant_evaluation, ← Category.assoc, ← Category.assoc, cancel_mono] at h₂
    have hs : graph ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom
        (coordinateOnMarked (k := k) (A := Rᵤ) (ι := ι) j Rδ).toRingHom) :=
      incidenceInProduct_snd (k := k) (A := Rᵤ) j Rδ
    simpa only [Category.assoc f, Category.assoc g, hs] using h₂

theorem exists_discriminantChart (x : (W).toScheme) :
    ∃ (V : ProjectiveChart i) (a : sections p V), x.val ∈ Set.range (discriminantChart p V a ι) := by
  obtain ⟨V,s,hs⟩ := TopologicalSpace.Opens.mem_iSup.mp x.property
  obtain ⟨a,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp s.property
  let g := Spec.map (CommRingCat.ofHom (algebraMap (invariantRing k (sections p V) ι)
    (discriminantOpen (k := k) (ι := ι) a)))
  have eq : g.opensRange = PrimeSpectrum.basicOpen (discriminant (k := k) (ι := ι) a) :=
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range _ _)
  obtain ⟨t,ht⟩ := (show s.val ∈ g.opensRange from eq ▸ ha)
  exact ⟨V,a,t,(congrArg (unorderedChart p V ι) ht).trans hs⟩

abbrev configurationGraph :=
  pullback.lift (π ∣_ W) (configurationEvaluation p j) (configurationEvaluation_over p j).symm

theorem configurationGraph_mono : Mono (configurationGraph p (i := i) j) := by
  constructor
  intro T f g eq
  have first := congrArg (· ≫ pullback.fst _ _) eq
  have second := congrArg (· ≫ pullback.snd _ _) eq
  simp only [configurationGraph, Category.assoc, pullback.lift_fst] at first
  simp only [configurationGraph, Category.assoc, pullback.lift_snd] at second
  let inc := (π ⁻¹ᵁ W).ι
  have base : f ≫ inc ≫ π = g ≫ inc ≫ π := by
    simpa only [Category.assoc, morphismRestrict_ι] using congrArg (· ≫ (W).ι) first
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨V,b,hb⟩ := exists_discriminantChart p (i := i) ((f ≫ (π ∣_ W)) x)
  let d := discriminantChart p V b ι
  let O := (f ≫ inc ≫ π) ⁻¹ᵁ d.opensRange
  have hx : x ∈ O := by
    change (f ≫ inc ≫ π) x ∈ d.opensRange
    rw [← morphismRestrict_ι]
    exact hb
  refine ⟨O,hx,?_⟩
  let t := IsOpenImmersion.lift d (O.ι ≫ f ≫ inc ≫ π) (by rintro _ ⟨y,rfl⟩; exact y.property)
  have ht : t ≫ d = O.ι ≫ f ≫ inc ≫ π := IsOpenImmersion.lift_fac _ _ _
  let sq := discriminantChart_square p j V b
  let l := sq.lift t (O.ι ≫ f ≫ inc) (by rw [ht, Category.assoc, Category.assoc])
  let r := sq.lift t (O.ι ≫ g ≫ inc) (by rw [ht, base, Category.assoc, Category.assoc])
  have e : l = r := by
    apply markedDiscriminant_ext p j V b
    · exact (sq.lift_fst ..).trans (sq.lift_fst ..).symm
    · have hl : l ≫ markedDiscriminantChart p j V b = O.ι ≫ f ≫ inc := sq.lift_snd ..
      have hr : r ≫ markedDiscriminantChart p j V b = O.ι ≫ g ≫ inc := sq.lift_snd ..
      rw [← Category.assoc l, hl, ← Category.assoc r, hr]
      simpa only [configurationEvaluation, Category.assoc] using congrArg (O.ι ≫ ·) second
  apply (cancel_mono inc).mp
  simpa only [l,r,sq.lift_snd,Category.assoc] using congrArg (· ≫ markedDiscriminantChart p j V b) e

theorem configurationGraph_closed [LocallyOfFiniteType p] [IsSeparated p] :
    IsClosedImmersion (configurationGraph p (i := i) j) := by
  haveI : IsFinite (configurationGraph p (i := i) j ≫ pullback.fst _ _) := by
    simpa only [configurationGraph, pullback.lift_fst] using (globalConfiguration_finite_etale p (i := i) j).1
  rw [IsClosedImmersion.iff_isFinite_and_mono]
  exact ⟨IsFinite.of_comp _ (pullback.fst _ _),configurationGraph_mono p j⟩

end
end ConjectureEGeometry.ProjectiveQuotient
