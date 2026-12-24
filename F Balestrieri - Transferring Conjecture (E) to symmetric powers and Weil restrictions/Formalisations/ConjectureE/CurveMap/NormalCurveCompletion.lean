import ConjectureE.CurveMap.CurveCompletion
import ConjectureE.CurveMap.BoundaryDivisor

/-! # Normal completion of an affine étale curve -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ConjectureEGeometry.PrincipalOrders
open scoped Polynomial nonZeroDivisors
namespace ConjectureE.CurveMap
open Family ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {U Y : Scheme.{0}}

def NormalStalks (U : Scheme.{0}) := ∀ x : U, IsIntegrallyClosed (U.presheaf.stalk x)

theorem normal_line (q : U ⟶ line k) [Etale q] [IsIntegral U] [IsLocallyNoetherian U] :
    NormalStalks U := by
  intro x
  let B := U.presheaf.stalk x
  let A := (line k).presheaf.stalk (q x)
  letI : Algebra A B := (q.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (q.stalkMap x).hom)
  haveI : Algebra.EssFiniteType A B := LocallyOfFiniteType.stalkMap q x
  haveI : Algebra.FormallyUnramified A B := FormallyUnramified.stalkMap q x
  haveI : IsPrincipalIdealRing A :=
    IsPrincipalIdealRing.of_surjective (Spec.stalkIso (.of k[X]) (q x)).inv.hom
      (ConcreteCategory.bijective_of_isIso _).surjective
  by_cases h : IsField B
  · letI := h.toField
    exact inferInstanceAs (IsIntegrallyClosed B)
  have hm : (IsLocalRing.maximalIdeal B).IsPrincipal := by
    rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := A) (S := B)]
    infer_instance
  haveI : IsDiscreteValuationRing B := ((IsDiscreteValuationRing.TFAE B h).out 4 0).mp hm
  infer_instance

theorem NormalStalks.affine [IsIntegral U] (h : NormalStalks U)
    (V : U.Opens) (hv : IsAffineOpen V) [Nonempty V] : IsIntegrallyClosed Γ(U,V) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p hp hmax
  have e : ∃ x : V, (hv.primeIdealOf x).asIdeal = p := by
    let t : Spec Γ(U,V) := ⟨p,hmax.isPrime⟩
    refine ⟨hv.isoSpec.inv t,?_⟩
    rw [IsAffineOpen.primeIdealOf,← Scheme.Hom.comp_apply,Iso.inv_hom_id]
    rfl
  obtain ⟨x,rfl⟩ := e
  letI := TopCat.Presheaf.algebra_section_stalk U.presheaf x
  haveI := hv.isLocalization_stalk x
  haveI := h x.val
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv (hv.primeIdealOf x).asIdeal.primeCompl (U.presheaf.stalk x.val)
      (Localization.AtPrime (hv.primeIdealOf x).asIdeal)).toRingEquiv

theorem NormalStalks.of_affine {V : U.Opens} (hv : IsAffineOpen V)
    [IsDomain Γ(U,V)] [IsIntegrallyClosed Γ(U,V)] (x : U) (hx : x ∈ V) :
    IsIntegrallyClosed (U.presheaf.stalk x) := by
  let p := (hv.primeIdealOf ⟨x,hx⟩).asIdeal
  letI := TopCat.Presheaf.algebra_section_stalk U.presheaf (⟨x,hx⟩ : V)
  haveI := hv.isLocalization_stalk ⟨x,hx⟩
  exact isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors

theorem normal_closure (A B : Type) [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain B] [IsIntegrallyClosed B] :
    IsIntegrallyClosed (integralClosure A B) :=
  IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _ B

theorem NormalStalks.normalization [IsIntegral U] [IsIntegral Y] (h : NormalStalks U)
    (g : U ⟶ Y) [IsAffineHom g] [IsDominant g] : NormalStalks g.normalization := by
  intro x
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show g.fromNormalization x ∈ (⊤ : Y.Opens) from trivial)
  let W := g ⁻¹ᵁ V
  haveI : Nonempty V := ⟨_,hx⟩
  haveI : Nonempty W := by
    refine ⟨genericPoint U,show g (genericPoint U) ∈ V from ?_⟩
    rw [generic_image g]
    exact ((genericPoint_spec Y).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  haveI := h.affine W (hV.preimage g)
  letI : Algebra Γ(Y,V) Γ(U,W) := (g.app V).hom.toAlgebra
  haveI := normal_closure Γ(Y,V) Γ(U,W)
  let B := g.fromNormalization ⁻¹ᵁ V
  haveI : Nonempty B := ⟨x,hx⟩
  haveI : IsIntegrallyClosed Γ(g.normalization,B) :=
    IsIntegrallyClosed.of_equiv (g.normalizationObjIso hV).symm.commRingCatIsoToRingEquiv
  exact NormalStalks.of_affine (hV.preimage g.fromNormalization) x hx

/-- Complete an affine curve, étale over a line, along its given map
to a proper scheme while keeping all stalks integrally closed. -/
theorem complete_normal [CharZero k] (C : Curve.{0}) [IsAffine C.scheme]
    (q : C.scheme ⟶ line k) [Etale q]
    (p : Y ⟶ Spec (.of k)) [IsProper p] (g : C.scheme ⟶ Y)
    [LocallyOfFiniteType g] [IsSeparated g] [LocallyQuasiFinite g] :
    ∃ (D : Curve.{0}) (j : C.scheme ⟶ D.scheme) (b : D.scheme ⟶ Y),
      IsOpenImmersion j ∧ IsFinite b ∧ j ≫ b = g ∧ NormalStalks D.scheme := by
  haveI := integral_image g
  let f := g.toImage
  have he : f ≫ g.imageι = g := g.toImage_imageι
  haveI : LocallyOfFiniteType (f ≫ g.imageι) := by rw [he]; infer_instance
  haveI : IsSeparated (f ≫ g.imageι) := by rw [he]; infer_instance
  haveI : LocallyQuasiFinite (f ≫ g.imageι) := by rw [he]; infer_instance
  haveI := locallyOfFiniteType_of_comp f g.imageι
  haveI := IsSeparated.of_comp f g.imageι
  haveI := LocallyQuasiFinite.of_comp f g.imageι
  let r := g.imageι ≫ p
  haveI : IsAffineHom (f ≫ r) := isAffineHom_of_isAffine _
  haveI := IsAffineHom.of_comp f r
  haveI := finite_normalization f r
  haveI := LocallyOfFiniteType.isLocallyNoetherian (f.fromNormalization ≫ r)
  haveI := QuasiCompact.compactSpace_of_compactSpace (f.fromNormalization ≫ r)
  haveI : IsNoetherian f.normalization := ⟨⟩
  let D : Curve := ⟨f.normalization,
    (dim_open f.toNormalization (f.fromNormalization ≫ r)).symm.trans C.dimension⟩
  exact ⟨D,f.toNormalization,f.fromNormalization ≫ g.imageι,inferInstance,inferInstance,
    by rw [← Category.assoc,f.toNormalization_fromNormalization,he],
    (normal_line q).normalization f⟩

end
end ConjectureE.CurveMap
