import ConjectureE.BrauerGeometry.ProductNormalSections
import ConjectureE.CurveMap.SmoothNormality
import ConjectureE.SymmetricModels.ProperInertia

/-! # Separating conjugates of the generic sheet by a proper target -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal SheafLift CurveMap ChowFiniteOrder
variable {k : Type} [Field k] {X V T U Y Z S : Scheme.{0}}

variable [IsIntegral S] [IsIntegral X] [IsIntegral U] (j : U ⟶ X) [IsOpenImmersion j]
    (a : U ⟶ Y) (f : T ⟶ Y) (g : S ⟶ U) (t : S ⟶ T) (ht : t ≫ f = g ≫ a)
    [Mono (pullback.lift t g ht)] [IsDominant (g ≫ j)]

omit [IsIntegral U] in
theorem over_generic (w : Spec X.functionField ⟶ U) (hw : w ≫ j = genericMorphism X) :
    genericMorphism S ≫ g = spec (CurveMap.pull (g ≫ j)) ≫ w := by
  apply (cancel_mono j).mp
  rw [Category.assoc,Category.assoc,hw]
  exact (pull_spec (g ≫ j)).symm

include ht in
theorem separates_generic {B : Type} [Field B] [Algebra X.functionField B] :
    letI := (CurveMap.pull (g ≫ j)).toAlgebra
    ∀ i l : S.functionField →ₐ[X.functionField] B,
      spec i.toRingHom ≫ genericMorphism S ≫ t = spec l.toRingHom ≫ genericMorphism S ≫ t → i = l := by
  letI := (CurveMap.pull (g ≫ j)).toAlgebra
  intro i l he
  suffices hi : spec i.toRingHom = spec l.toRingHom by
    exact AlgHom.ext (fun x => DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
      (Spec.map_injective hi)) x)
  apply (cancel_mono (genericMorphism S)).mp
  apply (cancel_mono (pullback.lift t g ht)).mp
  apply pullback.hom_ext
  · simpa only [Category.assoc,pullback.lift_fst] using he
  · simp only [Category.assoc,pullback.lift_snd]
    obtain ⟨w,hw⟩ := generic_lift j
    rw [over_generic j g w hw,← Category.assoc,← Category.assoc,spec_comp,spec_comp,
      show i.toRingHom.comp (CurveMap.pull (g ≫ j)) = algebraMap X.functionField B from i.comp_algebraMap,
      show l.toRingHom.comp (CurveMap.pull (g ≫ j)) = algebraMap X.functionField B from l.comp_algebraMap]

theorem generic_spec (A : X.Opens) (hA : IsAffineOpen A) [Nonempty A] :
    spec (algebraMap Γ(X,A) X.functionField) ≫ hA.fromSpec = genericMorphism X :=
  hA.fromSpecStalk_eq_fromSpecStalk
    (((genericPoint_spec X).mem_open_set_iff A.isOpen).mpr (by simpa using ‹Nonempty A›))

variable [CharZero k] (p : X ⟶ space k) [Smooth p] (s : Y ⟶ space k) [IsProper s]
    (ha : a ≫ s = j ≫ p) [IsFinite f] [Etale f] [IsFinite g] [Etale g]

include ht ha in
theorem etale_sheet (A : X.Opens) (hA : IsAffineOpen A) [Nonempty A] :
    letI := ((g ≫ j).app A).hom.toAlgebra
    Algebra.Etale Γ(X,A) (integralClosure Γ(X,A) Γ(S,(g ≫ j) ⁻¹ᵁ A)) := by
  let R := Γ(X,A)
  let K := X.functionField
  let L := S.functionField
  let u := g ≫ j
  let B := Γ(S,u ⁻¹ᵁ A)
  haveI : Nonempty (u ⁻¹ᵁ A) := by
    refine ⟨genericPoint S, show u (genericPoint S) ∈ A from ?_⟩
    rw [generic_image u]
    exact ((genericPoint_spec X).mem_open_set_iff A.isOpen).mpr (by simpa using ‹Nonempty A›)
  let c := Spec.preimage (hA.fromSpec ≫ p)
  letI : Algebra k R := c.hom.toAlgebra
  haveI : Algebra.Smooth k R := RingHom.smooth_algebraMap.mp <|
    (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := c)).mp
      (by unfold c; rw [Spec.map_preimage]; infer_instance)
  haveI := (normal_smooth p).affine A hA
  haveI := functionField_isFractionRing_of_isAffineOpen X A hA
  letI : Algebra K L := (CurveMap.pull u).toAlgebra
  haveI : FiniteDimensional K L := finite_pull u
  letI : Algebra R B := (u.app A).hom.toAlgebra
  letI : Algebra R L := Algebra.compHom L (algebraMap R B)
  haveI : IsScalarTower R B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun x => (pull_section u A x).symm
  obtain ⟨w,hw⟩ := generic_lift j
  have hu : (genericMorphism S ≫ t) ≫ f = spec (algebraMap K L) ≫ w ≫ a := by
    rw [Category.assoc,ht,← Category.assoc,over_generic j g w hw,Category.assoc]
    rfl
  have hv : (w ≫ a) ≫ s = spec ((algebraMap R K).comp (algebraMap k R)) := by
    rw [← spec_comp,show spec (algebraMap k R) = hA.fromSpec ≫ p from Spec.map_preimage _,
      ← Category.assoc,generic_spec A hA,Category.assoc,ha,← Category.assoc,hw]
  haveI : Algebra.Etale R (integralClosure R L) :=
    Symmetric.etale_in_field s f _ _ hu hv (fun i l => separates_generic j a f g t ht i l)
  let e := AlgEquiv.ofBijective (IsScalarTower.toAlgHom R B L).mapIntegralClosure
    (normal_closure_bijective (normal_smooth (g ≫ j ≫ p)) _ _)
  exact Algebra.Etale.of_equiv e.symm

end
end ConjectureE.BrauerGeometry.Ordered
