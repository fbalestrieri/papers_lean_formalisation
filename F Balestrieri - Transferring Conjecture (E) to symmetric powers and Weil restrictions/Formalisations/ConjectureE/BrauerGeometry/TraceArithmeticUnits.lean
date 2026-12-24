import ConjectureE.BrauerGeometry.TraceGeometricUnits
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAlgebraicClosureDegree
import ConjectureE.BrauerGeometry.TraceEvaluation

/-! # Arithmetic units on each field level of the ordered configuration -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open RootTrace
variable [CharZero k] (p : X ⟶ space k)

theorem descend_units [GeometricallyIntegral p] [LocallyOfFiniteType p] [IsSeparated p]
    {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsGalois k Ω]
    {q : Y ⟶ space Ω} {r : Y ⟶ X}
    (sq : IsPullback r q p (spec (algebraMap k Ω)))
    (hz : ∀ n : ℕ, 0 < n → Subsingleton (H Y n 1)) :
    Function.Bijective (Units.map (scalar p).toMonoidHom) := by
  haveI : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
  haveI : GeometricallyIntegral q := MorphismProperty.of_isPullback sq inferInstance
  haveI : AlgebraicGeometry.IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  haveI : LocallyOfFiniteType q := MorphismProperty.of_isPullback sq inferInstance
  haveI : IsSeparated q := MorphismProperty.of_isPullback sq inferInstance
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  haveI : Nonempty (⊤ : X.Opens) := by simp
  haveI : Nonempty (⊤ : Y.Opens) := by simp
  haveI : Flat (spec (algebraMap k Ω)) := (HasRingHomProperty.Spec_iff (P := @Flat)
    (φ := CommRingCat.ofHom (algebraMap k Ω))).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  haveI : Surjective (spec (algebraMap k Ω)) :=
    ⟨fun _ => ⟨IsLocalRing.closedPoint _,Subsingleton.elim _ _⟩⟩
  haveI : Flat r := MorphismProperty.of_isPullback sq.flip inferInstance
  haveI : Surjective r := MorphismProperty.of_isPullback sq.flip inferInstance
  refine ⟨Units.map_injective (scalar p).injective,fun v => ?_⟩
  obtain ⟨t,ht⟩ := geometric_unit q hz (Units.map r.appTop.hom.toMonoidHom v)
  change scalar q t = r.appTop.hom v.val at ht
  have h (g : Gal(Ω/k)) : g t = t := by
    have e : r ≫ p = (q ≫ spec g.toAlgHom.toRingHom) ≫ spec (algebraMap k Ω) := by
      rw [Category.assoc,spec_comp]
      exact sq.w.trans (congrArg (fun f => q ≫ spec f) g.toAlgHom.comp_algebraMap.symm)
    let a := sq.lift _ _ e
    apply (scalar q).injective
    have H := scalar_natural q q a g.toAlgHom.toRingHom (sq.lift_snd ..) t
    change a.appTop.hom (scalar q t) = scalar q (g t) at H
    rw [← H,ht]
    change (r.appTop ≫ a.appTop).hom _ = r.appTop.hom _
    rw [← Scheme.Hom.comp_appTop,show a ≫ r = r from sq.lift_fst ..]
  obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed t).mpr h
  have hv : scalar p u = v.val := by
    apply app_injective r
    rw [scalar_natural p q r (algebraMap k Ω) sq.w,hu,ht]
  have hu₀ : u ≠ 0 := by
    intro he
    rw [he,map_zero] at hv
    exact v.ne_zero hv.symm
  exact ⟨Units.mk0 u hu₀,Units.ext hv⟩

abbrev FirstZeros (p : X ⟶ space k) :=
  ∀ n : ℕ, 0 < n → FirstZero p n

variable [GeometricallyIntegral p] [LocallyOfFiniteType p] [IsSeparated p]

theorem units_ground (hz : FirstZeros p) :
    Function.Bijective (Units.map (scalar p).toMonoidHom) :=
  descend_units p (IsPullback.of_hasPullback p (spec (algebraMap k (AlgebraicClosure k)))) hz

theorem units_level (hz : FirstZeros p) (L : Level k) :
    Function.Bijective (Units.map (scalar (extensionStructure L p)).toMonoidHom) := by
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  haveI : LocallyOfFiniteType (extensionStructure L p) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd p (fieldExtensionMap L)))
  haveI : IsSeparated (extensionStructure L p) :=
    inferInstanceAs (IsSeparated (pullback.snd p (fieldExtensionMap L)))
  haveI : GeometricallyIntegral (extensionStructure L p) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd p (fieldExtensionMap L)))
  haveI : IsGalois L (AlgebraicClosure k) := { }
  exact descend_units _ (scalarMap_square p L.toIntermediateField.val) hz

theorem ground_constant {V : Scheme.{0}} {U : V.Etale} (s : U.left ⟶ space k)
    [GeometricallyIntegral s] [LocallyOfFiniteType s] [IsSeparated s] (hz : FirstZeros s) :
    Function.Bijective (constantUnit U s) := by
  have h := units_ground s hz
  exact ⟨fun a b e => Additive.toMul.injective (h.1 ((sectionsUnits U).injective e)),
    fun x => by
      obtain ⟨u,hu⟩ := h.2 ((sectionsUnits U).symm x).toMul
      exact ⟨Additive.ofMul u,by
        rw [constantUnit_apply,show (Additive.ofMul u).toMul = u from rfl,hu]
        exact (sectionsUnits U).apply_symm_apply _⟩⟩

end
end ConjectureE.BrauerGeometry.Trace
