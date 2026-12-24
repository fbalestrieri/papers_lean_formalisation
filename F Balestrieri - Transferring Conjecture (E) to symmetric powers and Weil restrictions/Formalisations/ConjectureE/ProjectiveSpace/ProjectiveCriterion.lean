import ConjectureE.ProjectiveSpace.PrincipalEquations
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # A projectivity criterion from affine charts -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k I S : Type} [Field k] [SemilatticeInf S] {X Y : Scheme.{0}}

/-- A map is a monomorphism if each chart maps monomorphically and is
saturated for equality of images. -/
theorem mono_of_charts (C : X.OpenCover) (f : X ⟶ Y)
    (hm : ∀ i, Mono (C.f i ≫ f))
    (hs : ∀ i (x : C.X i) (y : X), f (C.f i x) = f y → y ∈ Set.range (C.f i)) :
    Mono f := by
  constructor
  intro T a b e
  apply Scheme.Cover.hom_ext (C.pullback₁ a)
  intro i
  let l := pullback.fst a (C.f i)
  let r := pullback.snd a (C.f i)
  have he : l ≫ a = r ≫ C.f i := pullback.condition
  change l ≫ a = l ≫ b
  have h : Set.range (l ≫ b) ⊆ Set.range (C.f i) := by
    rintro _ ⟨z,rfl⟩
    refine hs i (r z) _ ?_
    change ((r ≫ C.f i) ≫ f) z = ((l ≫ b) ≫ f) z
    rw [← he, Category.assoc, Category.assoc, e]
  let s := IsOpenImmersion.lift (C.f i) (l ≫ b) h
  have eq : s ≫ C.f i = l ≫ b := IsOpenImmersion.lift_fac _ _ _
  haveI := hm i
  have ers : r = s := by
    rw [← cancel_mono (C.f i ≫ f), ← Category.assoc, ← Category.assoc,
      ← he, eq, Category.assoc, Category.assoc, e]
  rw [he, ers, eq]

/-- The diagram of affine open immersions realizing a system of rings. -/
structure Atlas (p : X ⟶ Spec (.of k)) (D : ChartRings S) where
  inc : ∀ U, Spec (D.ring U) ⟶ X
  isOpen : ∀ U, IsOpenImmersion (inc U)
  restrict : ∀ {V U : S} (h : V ≤ U), Spec.map (CommRingCat.ofHom (D.res h)) ≫ inc U = inc V
  overlap : ∀ U V, Set.range (inc U) ∩ Set.range (inc V) ⊆ Set.range (inc (U ⊓ V))
  c : ∀ U, k →+* D.ring U
  over : ∀ U, inc U ≫ p = Spec.map (CommRingCat.ofHom (c U))

attribute [instance] Atlas.isOpen

namespace Atlas

variable {p : X ⟶ Spec (.of k)} {D : ChartRings S} (A : Atlas p D) (L : Equations D I)

theorem c_natural {V U : S} (h : V ≤ U) : (D.res h).comp (A.c U) = A.c V := by
  have he : CommRingCat.ofHom ((D.res h).comp (A.c U)) = CommRingCat.ofHom (A.c V) := by
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← A.over, ← A.over, ← Category.assoc, A.restrict]
  exact congrArg CommRingCat.Hom.hom he

theorem finite_type [LocallyOfFiniteType p] (V : S) : (A.c V).FiniteType := by
  have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (A.c V))) := by
    rw [← A.over]
    infer_instance
  exact HasRingHomProperty.Spec_iff.mp h

def Covers : Prop := ∀ x : X, ∃ i, x ∈ Set.range (A.inc (L.U i))

def cover (h : A.Covers L) : X.OpenCover where
  I₀ := I
  X i := Spec (L.R i)
  f i := A.inc (L.U i)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨h, fun i => A.isOpen (L.U i)⟩

theorem overlap_eq {U V : S} (a : Spec (D.ring U) ⟶ Y) (b : Spec (D.ring V) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom (D.res (inf_le_left : U ⊓ V ≤ U))) ≫ a =
      Spec.map (CommRingCat.ofHom (D.res (inf_le_right : U ⊓ V ≤ V))) ≫ b) :
    pullback.fst (A.inc U) (A.inc V) ≫ a = pullback.snd (A.inc U) (A.inc V) ≫ b := by
  let l := pullback.fst (A.inc U) (A.inc V)
  let r := pullback.snd (A.inc U) (A.inc V)
  have hr : Set.range (l ≫ A.inc U) ⊆ Set.range (A.inc (U ⊓ V)) := by
    rintro _ ⟨z,rfl⟩
    apply A.overlap
    exact ⟨⟨l z,rfl⟩,⟨r z,congrArg (fun f => f z)
      (show r ≫ A.inc V = l ≫ A.inc U from pullback.condition.symm)⟩⟩
  let s := IsOpenImmersion.lift _ _ hr
  have hs : s ≫ A.inc (U ⊓ V) = l ≫ A.inc U := IsOpenImmersion.lift_fac _ _ _
  have hl : l = s ≫ Spec.map (CommRingCat.ofHom (D.res (inf_le_left : U ⊓ V ≤ U))) := by
    rw [← cancel_mono (A.inc U), Category.assoc, A.restrict, hs]
  have hk : r = s ≫ Spec.map (CommRingCat.ofHom (D.res (inf_le_right : U ⊓ V ≤ V))) := by
    rw [← cancel_mono (A.inc V), Category.assoc, A.restrict, hs]
    exact pullback.condition.symm
  change l ≫ a = r ≫ b
  rw [hl, hk, Category.assoc, Category.assoc, h]

theorem image_overlap (i j : I) (x : Spec (L.R i))
    (hx : x ∈ PrimeSpectrum.basicOpen (L.s i j)) :
    A.inc (L.U i) x ∈ Set.range (A.inc (L.U j)) := by
  let V := L.U i ⊓ L.U j
  let r := D.res (inf_le_left : V ≤ L.U i)
  letI := r.toAlgebra
  haveI : IsLocalization.Away (L.s i j) (D.ring V) := by
    have e := L.loc i j (le_refl _)
    rw [D.res_id, RingHom.id_apply] at e
    exact e
  have hr : Set.range (Spec.map (CommRingCat.ofHom r)) =
      (PrimeSpectrum.basicOpen (L.s i j) : Set (PrimeSpectrum (L.R i))) :=
    PrimeSpectrum.localization_away_comap_range (D.ring V) _
  have hx' : x ∈ Set.range (Spec.map (CommRingCat.ofHom r)) := by rw [hr]; exact hx
  obtain ⟨z,rfl⟩ := hx'
  refine ⟨Spec.map (CommRingCat.ofHom (D.res (inf_le_right : V ≤ L.U j))) z, ?_⟩
  exact congrArg (fun f : Spec (D.ring V) ⟶ X => f z)
    ((A.restrict (inf_le_right : V ≤ L.U j)).trans
      (A.restrict (inf_le_left : V ≤ L.U i)).symm)

theorem glue {n d : ℕ} (h : A.Covers L) (u : I → Fin (n+1)) (v : ∀ i, Fin (n+1) → L.R i)
    (hv : ∀ t, L.Compatible d (fun i => v i t)) (hu : ∀ i, v i (u i) = 1) :
    ∃ f : X ⟶ Proj (projGrading k n), ∀ i,
      A.inc (L.U i) ≫ f = affinePoint (A.c (L.U i)) (v i) (u i) (hu i) := by
  let a i := affinePoint (A.c (L.U i)) (v i) (u i) (hu i)
  have he (i j : I) : pullback.fst (A.inc (L.U i)) (A.inc (L.U j)) ≫ a i =
      pullback.snd (A.inc (L.U i)) (A.inc (L.U j)) ≫ a j := by
    apply A.overlap_eq
    simp only [a, affinePoint_natural, A.c_natural]
    exact (affinePoint_scaled _ _ _ _ (fun t => hv t i j inf_le_left inf_le_right) _ _ _ _).symm
  let C := A.cover L h
  exact ⟨C.glueMorphisms a he, fun i => C.ι_glueMorphisms a he i⟩

/-- Make a power of a prescribed section a coordinate in a projective
embedding. On each chart its nonvanishing locus is unchanged. -/
theorem prescribe [IsProper p] [Finite I] (h : A.Covers L) {d₀ : ℕ} (hd₀ : 0 < d₀)
    {a : ∀ i, L.R i} (ha : L.Compatible d₀ a) :
    ∃ (n : ℕ) (f : X ⟶ Proj (projGrading k n)) (t : Fin (n+1)),
      IsClosedImmersion f ∧ f ≫ projectiveStructure k n = p ∧
        ∀ (i : I) (x : Spec (L.R i)),
          f (A.inc (L.U i) x) ∈ Proj.basicOpen (projGrading k n) (MvPolynomial.X t) ↔
            x ∈ PrimeSpectrum.basicOpen (a i) := by
  obtain ⟨d,n,u,v,hd,hv,he,hs,t,e,he',_,ht⟩ :=
    L.coordinates_with_section hd₀ ha (fun i => A.c (L.U i)) (fun i => A.finite_type (L.U i))
  have hu (i : I) : v i (u i) = 1 := by rw [he, L.diag, one_pow]
  obtain ⟨f,hf⟩ := A.glue L h u v hv hu
  let C := A.cover L h
  have hp : f ≫ projectiveStructure k n = p := by
    apply C.hom_ext
    intro i
    change A.inc (L.U i) ≫ f ≫ _ = A.inc (L.U i) ≫ p
    rw [← Category.assoc, hf, affinePoint_over, A.over]
  have coord (i : I) (x : Spec (L.R i)) :
      f (A.inc (L.U i) x) ∈ Proj.basicOpen (projGrading k n) (MvPolynomial.X t) ↔
        x ∈ PrimeSpectrum.basicOpen (a i) := by
    rw [← Scheme.Hom.comp_apply, hf, ← Scheme.Hom.mem_preimage,
      affinePoint_preimage, ht, PrimeSpectrum.basicOpen_pow _ _ he']
  refine ⟨n,f,t,?_,hp,coord⟩
  haveI := ProjectiveSpace.proper k n
  haveI : IsProper (f ≫ projectiveStructure k n) := hp.symm ▸ inferInstanceAs (IsProper p)
  refine (IsClosedImmersion.iff_isProper_and_mono f).mpr
    ⟨IsProper.of_comp f (projectiveStructure k n), mono_of_charts C f ?_ ?_⟩
  · intro i
    change Mono (A.inc (L.U i) ≫ f)
    obtain ⟨r,hr,er⟩ := affinePoint_factor _ _ (u i) (hu i) (hs i)
    rw [hf, ← er]
    infer_instance
  · intro i x y hy
    obtain ⟨j,z,rfl⟩ := h y
    have H (l : I) (t : Spec (L.R l)) :
        f (A.inc (L.U l) t) ∈ Proj.basicOpen (projGrading k n) (MvPolynomial.X (u i)) ↔
          t ∈ PrimeSpectrum.basicOpen (L.s l i) := by
      rw [← Scheme.Hom.comp_apply, hf, ← Scheme.Hom.mem_preimage,
        affinePoint_preimage, he, PrimeSpectrum.basicOpen_pow _ _ hd]
    apply A.image_overlap L j i
    apply (H j z).mp
    rw [← hy]
    exact (H i x).mpr (by simp [L.diag])

/-- A proper scheme with finitely many principal affine charts satisfying
the ratio identities is projective, with no reducedness hypothesis. -/
theorem projective [IsProper p] [Finite I] (h : A.Covers L) : ProjectiveOver p := by
  have hz : L.Compatible 1 (fun _ => 0) := by intro i j V hi hj; simp
  obtain ⟨n,f,_,hf,hp,_⟩ := A.prescribe L h Nat.zero_lt_one hz
  exact ⟨n,f,hf,hp⟩

end Atlas
end
end ConjectureE.ProjectiveSpace
