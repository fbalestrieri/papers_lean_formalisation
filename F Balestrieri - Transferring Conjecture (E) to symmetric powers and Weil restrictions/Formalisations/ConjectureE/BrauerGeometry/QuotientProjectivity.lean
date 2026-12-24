import ConjectureE.BrauerGeometry.QuotientAtlas

/-! # Projectivity of symmetric quotients by products of linear chart sections -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Quotient
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal SheafLift
open AffineSymmetricPower ProjectiveQuotient SymmetricPowerCharts ProjectiveSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ ι : Type} [Field k] {X V T U Y Z S : Scheme.{0}} {m : ℕ}
    [Fintype ι] [DecidableEq ι] (p : X ⟶ space k)
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))
open AuxiliaryProduct

section Projective

theorem projective_of_closed [UniversallyClosed p] [LocallyOfFiniteType p]
    {A I : Type} [SemilatticeInf A] [Finite I]
    {D : ChartRings A} (C : Atlas p D) (L : Equations D I) (h : C.Covers L) :
    ProjectiveOver p := by
  obtain ⟨d,n,u,v,hd,hv,he,hs⟩ :=
    L.coordinates (fun i => C.c (L.U i)) (fun i => C.finite_type (L.U i))
  have hu (i : I) : v i (u i) = 1 := by rw [he, L.diag, one_pow]
  obtain ⟨f,hf⟩ := C.glue L h u v hv hu
  let T := C.cover L h
  have hp : f ≫ projectiveStructure k n = p := by
    apply T.hom_ext
    intro i
    change C.inc (L.U i) ≫ f ≫ _ = C.inc (L.U i) ≫ p
    rw [← Category.assoc, hf, affinePoint_over, C.over]
  haveI : Mono f := by
    apply mono_of_charts T
    · intro i
      change Mono (C.inc (L.U i) ≫ f)
      obtain ⟨r,_,er⟩ := affinePoint_factor _ _ (u i) (hu i) (hs i)
      rw [hf, ← er]
      infer_instance
    intro i x y hy
    obtain ⟨j,z,rfl⟩ := h y
    have H (l : I) (t : Spec (L.R l)) :
        f (C.inc (L.U l) t) ∈ Proj.basicOpen (projGrading k n) (MvPolynomial.X (u i)) ↔
          t ∈ PrimeSpectrum.basicOpen (L.s l i) := by
      rw [← Scheme.Hom.comp_apply, hf, ← Scheme.Hom.mem_preimage,
        affinePoint_preimage, he, PrimeSpectrum.basicOpen_pow _ _ hd]
    apply C.image_overlap L j i
    apply (H j z).mp
    rw [← hy]
    exact (H i x).mpr (by simp [L.diag])
  haveI := ProjectiveSpace.proper k n
  haveI : IsSeparated p := by rw [← hp]; infer_instance
  haveI : IsProper p := ⟨⟩
  haveI : IsProper (f ≫ projectiveStructure k n) := hp.symm ▸ ‹IsProper p›
  exact ⟨n,f,(IsClosedImmersion.iff_isProper_and_mono f).mpr
    ⟨IsProper.of_comp f (projectiveStructure k n),inferInstance⟩,hp⟩

end Projective

variable [IsClosedImmersion i] [Infinite k] (m : ℕ)

local notation "G" => (Set.univ : Set (Equiv.Perm (Fin m)))
local notation "ε" => (∅ : Set (Equiv.Perm (Fin m)))
local notation "π" => Symmetric.Atlas.unordered p (i := i) (Fin m)
local notation "s" => quotientStructure p (i := i) G

theorem closed [IsProper p] : UniversallyClosed s := by
  haveI : Surjective π := Symmetric.Atlas.unordered_surjective p
  haveI : IsProper (quotientStructure p (i := i) ε) :=
    Symmetric.ordered_proper (Symmetric.Atlas.ordered_product p)
  haveI : UniversallyClosed (π ≫ s) := by
    rw [Symmetric.Atlas.unordered,forgetGlobal_over]
    infer_instance
  exact UniversallyClosed.of_comp_surjective π s

theorem linear_cover (x : globalQuotient p G (i := i)) :
    ∃ f : LinearForm σ k, x ∈ Set.range (chartInclusion p G (linearChart f i)) := by
  haveI : Surjective π := Symmetric.Atlas.unordered_surjective p
  obtain ⟨y,rfl⟩ := (π).surjective x
  obtain ⟨f,hf⟩ := exists_linear_chart fun j : Fin m => i (Symmetric.Atlas.entry p (i := i) j y)
  let V := linearChart f i
  obtain ⟨t,rfl⟩ := (Symmetric.Atlas.ordered_chart_range (ι := Fin m) p V y).mpr hf
  let a := (Symmetric.Atlas.emptyIso k (sections p V) (Fin m)).toRingEquiv.toRingHom
  refine ⟨f,forgetChart p (Set.subset_univ ε) V (spec a t),?_⟩
  change (forgetChart p (Set.subset_univ ε) V ≫ chartInclusion p G V) (spec a t) = _
  rw [← chart_forgetGlobal]
  rfl

theorem projective [IsProper p] : ProjectiveOver s := by
  haveI := closed p i m
  haveI := QuasiCompact.compactSpace_of_compactSpace s
  let D (f : LinearForm σ k) := (chartInclusion p G (linearChart f i)).opensRange
  have h : Set.univ ⊆ ⋃ f, (D f : Set (globalQuotient p G (i := i))) :=
    fun x _ => Set.mem_iUnion.mpr (linear_cover p i m x)
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover _ (fun f => (D f).isOpen) h
  let L := linearEquations i (fun f : T => f.val)
  apply projective_of_closed _ (atlas p (i := i) G) (equations p G L)
  intro x
  obtain ⟨f,hf,hx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
  exact ⟨⟨f,hf⟩,hx⟩

end
end ConjectureE.BrauerGeometry.Quotient
