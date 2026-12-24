import ConjectureE.SymmetricModels.Ordered

/-! # Ordered products on affine charts -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open AffineSymmetricPower
namespace Atlas
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Algebra k A]

abbrev projection (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (ι : Type) [Fintype ι] [DecidableEq ι] (i : ι) :=
  spec (coord k A ι i).toRingHom

omit [Algebra k A] [Fintype ι] [DecidableEq ι] in
theorem affine_product (c : k →+* A) (d : k →+* R)
    (π : ι → (A →+* R)) (h : ∀ i, (π i).comp c = d)
    (H : ∀ {B : Type} [CommRing B] (t : k →+* B) (v : ι → (A →+* B)),
      (∀ i, (v i).comp c = t) → ∃! w : R →+* B, w.comp d = t ∧ ∀ i, w.comp (π i) = v i) :
    BrauerGeometry.Ordered.Product (spec c) (spec d) (fun i => spec (π i)) where
  «over» i := by rw [spec_comp,h]
  universal {S} t x hx := by
    obtain ⟨w,⟨hw,hwi⟩,uniq⟩ := H (KummerChart.coord t).hom
      (fun i => (KummerChart.coord (x i)).hom) (fun i => by
        have h := congrArg KummerChart.coord (hx i)
        rw [spec,KummerChart.coord_nat] at h
        exact congrArg CommRingCat.Hom.hom h)
    let v : CommRingCat.of R ⟶ Γ(S,⊤) := CommRingCat.ofHom w
    let l : S ⟶ Spec (.of R) := (ΓSpec.adjunction.homEquiv S (Opposite.op _)) v.op
    have hl : KummerChart.coord l = v := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv v
    refine ⟨l,⟨?_,fun i => ?_⟩,fun a ha => ?_⟩
    · apply ext_to_Spec
      change KummerChart.coord (l ≫ spec d) = KummerChart.coord t
      rw [spec,KummerChart.coord_nat,hl]
      exact CommRingCat.hom_ext hw
    · apply ext_to_Spec
      change KummerChart.coord (l ≫ spec (π i)) = KummerChart.coord (x i)
      rw [spec,KummerChart.coord_nat,hl]
      exact CommRingCat.hom_ext (hwi i)
    apply ext_to_Spec
    change KummerChart.coord a = KummerChart.coord l
    rw [hl]
    refine CommRingCat.hom_ext (uniq (KummerChart.coord a).hom ⟨?_,fun i => ?_⟩)
    · have h := congrArg KummerChart.coord ha.1
      rw [spec,KummerChart.coord_nat] at h
      exact congrArg CommRingCat.Hom.hom h
    have e := congrArg KummerChart.coord (ha.2 i)
    rw [spec,KummerChart.coord_nat] at e
    exact congrArg CommRingCat.Hom.hom e

theorem affine_universal :
    BrauerGeometry.Ordered.Product (spec (algebraMap k A))
      (spec (algebraMap k (ProductAlgebra k A ι))) (projection k A ι) := by
  apply affine_product (algebraMap k A) _ (fun i => (coord k A ι i).toRingHom)
    (fun i => (coord k A ι i).comp_algebraMap)
  intro B _ t v hv
  letI : Algebra k B := t.toAlgebra
  let u (i : ι) : A →ₐ[k] B := { v i with commutes' := fun c => DFunLike.congr_fun (hv i) c }
  refine ⟨(evaluate u).toRingHom,⟨(evaluate u).comp_algebraMap,
    fun i => RingHom.ext fun c => evaluate_single u i c⟩,fun w hw => ?_⟩
  let z : ProductAlgebra k A ι →ₐ[k] B := { w with commutes' := fun c => DFunLike.congr_fun hw.1 c }
  have hz : z = evaluate u := by
    apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    intro c
    exact (DFunLike.congr_fun (hw.2 i) c).trans (evaluate_single u i c).symm
  exact congrArg AlgHom.toRingHom hz

end Atlas
end
end ConjectureE.Symmetric
