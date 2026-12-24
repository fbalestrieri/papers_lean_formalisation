import ConjectureE.SheafLift.ConstantChart
import ConjectureE.Tsen.FiniteSplitting

/-! # Generic vanishing on the affine line after finite constant extension -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal NormalOpen Polynomial
open scoped TensorProduct nonZeroDivisors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

theorem supported_units {R : Type} (F : Type) {M : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsNoetherianRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Field M] [Algebra R M] [Algebra F M] [IsScalarTower R F M] [FiniteDimensional F M]
    [IsGalois F M] {G : Type} [Finite G] (b : G → Mˣ) (r : R) (hr : r ≠ 0) :
    ∃ s : R, s ≠ 0 ∧ r ∣ s ∧ ∃ (_ : Algebra.Etale R (chart M s))
      (v : G → Sec (gm R) (Test M s)), ∀ g, (fieldValue (v g) : M) = b g := by
  let t := (Set.range fun g => (b g : M)) ∪ (Set.range fun g => ((b g)⁻¹ : Mˣ).val)
  have ht : t.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨a,ha,he⟩ := prepare (R := R) F M t ht
  let s := a*r
  have hn := mul_ne_zero ha hr
  obtain ⟨et,sub⟩ := he s hn (dvd_mul_right a r)
  let u : G → (chart M s)ˣ := fun g =>
    ⟨⟨b g,sub (Or.inl ⟨g,rfl⟩)⟩,⟨((b g)⁻¹ : Mˣ).val,sub (Or.inr ⟨g,rfl⟩)⟩,
      Subtype.ext (b g).val_inv,Subtype.ext (b g).inv_val⟩
  refine ⟨s,hn,dvd_mul_left _ _,et,fun g => unit R _ (u g),fun g => ?_⟩
  rw [fieldValue,asUnit_unit]
  rfl

attribute [local instance] Polynomial.algebra field_etale constants_etale

variable {k : Type} [Field k]

abbrev lineOpen (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K] (r : k[X]) :=
  test k[X] (Localization.Away (algebraMap k[X] K[X] r))

theorem smooth_line (k : Type) [Field k] : Smooth (Family.lineBase k) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom (algebraMap k k[X]))).mpr
    (RingHom.smooth_algebraMap.mpr (show Algebra.Smooth k k[X] from ⟨inferInstance,inferInstance⟩))

attribute [local instance] smooth_line

variable (F Ω : Type) [Field F] [Algebra k F] [Algebra k[X] F] [IsScalarTower k k[X] F]
    [IsFractionRing k[X] F] [Field Ω] [Algebra F Ω] [Algebra k Ω] [Algebra k[X] Ω]
    [IsScalarTower k F Ω] [IsScalarTower k[X] F Ω] [IsScalarTower k k[X] Ω]
    [IsAlgClosed Ω] [IsGalois F Ω] [CharZero k]

include F Ω in
theorem generic_splitting (a : lineClass k) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
      (_ : IsGalois k K) (s : k[X]), s ≠ 0 ∧ Lifts (gm k[X]) (value a (lineOpen k K s)) := by
  obtain ⟨L,r,hr,_,c,d⟩ := chart_defect F Ω a
  obtain ⟨K,b,hb⟩ := Tsen.rational_solution k F Ω (L := L.toIntermediateField) d.field
  let D := algebraicClosure k Ω
  let j : K →ₐ[k] Ω := D.val.comp K.toIntermediateField.val
  obtain ⟨M,i,l,ρ,v,hρ,hv⟩ := Tsen.supported_solution (L := L.toIntermediateField)
    (c := fun g h => fieldValue (c g h)) j b hb
  obtain ⟨s,hs,h,_,w,hw⟩ := supported_units (F := F) v r hr
  haveI : IsScalarTower k k[X] M := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply k k[X] Ω x)
  obtain ⟨m,hm,fix⟩ := constants_cover (F := F) l s hs
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,s,hs,?_⟩
  apply d.descend_chart (Family.lineBase k) m hm i h (ρ.comp (fixes F m).subtype)
    (fun g x => hρ g.val x) w
  intro g t
  rw [hw,hw,hw]
  exact hv g.val t.val (fix g) (fix t)

theorem generic_line (a : lineClass k) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K)
      (_ : IsGalois k K) (s : k[X]), s ≠ 0 ∧ Lifts (gm k[X]) (value a (lineOpen k K s)) := by
  let F' := FractionRing k[X]
  let Ω' := AlgebraicClosure F'
  haveI : IsGalois F' Ω' := { }
  exact generic_splitting F' Ω' a

end
end ConjectureE.SheafLift
