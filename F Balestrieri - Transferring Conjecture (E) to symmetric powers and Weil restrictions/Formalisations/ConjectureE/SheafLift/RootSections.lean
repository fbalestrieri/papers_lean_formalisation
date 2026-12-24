import ConjectureE.SheafLift.GlobalConstants

/-! # Sections of roots of unity and the map on constants -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y : Scheme.{0}} {T U : X.Etale} {V : Y.Etale} (n : ℕ)

theorem power_at (T : X.Etale) (x : Sec (multiplicativeGroup X) T) :
    atTest (n • 𝟙 (multiplicativeGroup X)) T x = n • x := by
  let F := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{0} ⋙ (evaluation _ _).obj (op T)
  change (F.map (n • 𝟙 (multiplicativeGroup X))).hom x = _
  rw [F.map_nsmul,F.map_id,AddCommGrpCat.hom_nsmul,AddMonoidHom.nsmul_apply]
  rfl

theorem root_iff (T : X.Etale) (x : Sec (multiplicativeGroup X) T) :
    (∃ z, atTest (kummerInclusion X n) T z = x) ↔ n • x = 0 := by
  let F := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{0} ⋙ (evaluation _ _).obj (op T)
  have he := (ShortComplex.exact_kernel (n • 𝟙 (multiplicativeGroup X))).map_of_mono_of_preservesKernel
    F (inferInstanceAs (Mono (kummerInclusion X n))) inferInstance
  rw [← power_at]
  constructor
  · rintro ⟨z,rfl⟩
    exact ConcreteCategory.congr_hom ((KummerSequence.sequence X n).map F).zero z
  · exact (ShortComplex.ab_exact_iff _).mp he x

abbrev sectionsUnits (T : X.Etale) :
    Additive Γ(T.left,⊤)ˣ ≃+ Sec (multiplicativeGroup X) T :=
  ((unitsSheafIso X).app (op T)).addCommGroupIsoToAddEquiv

def rootUnit (x : Sec (rootsOfUnity X n) T) : Γ(T.left,⊤)ˣ :=
  Additive.toMul ((sectionsUnits T).symm (atTest (kummerInclusion X n) T x))

theorem rootUnit_spec (x : Sec (rootsOfUnity X n) T) :
    unitSection X T (rootUnit n x) = atTest (kummerInclusion X n) T x :=
  (sectionsUnits T).apply_symm_apply _

theorem rootUnit_injective (T : X.Etale) : Function.Injective (rootUnit (T := T) n) := by
  intro x y h
  apply atTest_injective (kummerInclusion X n) T
  rw [← rootUnit_spec,← rootUnit_spec,h]

theorem rootUnit_pow (x : Sec (rootsOfUnity X n) T) : rootUnit n x ^ n = 1 := by
  have h := (root_iff n T _).mp ⟨x,rfl⟩
  have H := congrArg (sectionsUnits T).symm h
  rw [map_nsmul,map_zero] at H
  exact congrArg Additive.toMul H

theorem of_rootUnit (u : Γ(T.left,⊤)ˣ) (hu : u ^ n = 1) :
    ∃ x : Sec (rootsOfUnity X n) T, rootUnit n x = u := by
  have e : n • Additive.ofMul u = 0 := congrArg Additive.ofMul hu
  obtain ⟨x,hx⟩ := (root_iff n T (sectionsUnits T (Additive.ofMul u))).mpr
    (by rw [← map_nsmul,e,map_zero])
  refine ⟨x,?_⟩
  rw [rootUnit,hx,AddEquiv.symm_apply_apply]
  rfl

theorem rootUnit_pull (p : Y ⟶ X) (i : V.left ⟶ T.left)
    (hi : i ≫ T.hom = V.hom ≫ p) (x : Sec (rootsOfUnity X n) T) :
    rootUnit n ((rootsMap n p i hi).coeff x) = Units.map i.appTop.hom.toMonoidHom (rootUnit n x) := by
  apply (show Function.Injective (unitSection Y V) from (sectionsUnits V).injective)
  rw [rootUnit_spec,root_units,← rootUnit_spec,pull_units]

theorem rootUnit_res (i : U ⟶ T) (x : Sec (rootsOfUnity X n) T) :
    rootUnit n (res _ i x) = Units.map i.left.appTop.hom.toMonoidHom (rootUnit n x) := by
  apply (show Function.Injective (unitSection X U) from (sectionsUnits U).injective)
  rw [rootUnit_spec,natural,← rootUnit_spec]
  exact map_unitSection _ _

theorem root_injective (p : Y ⟶ X) (i : V.left ⟶ T.left)
    (hi : i ≫ T.hom = V.hom ≫ p) (h : Function.Injective i.appTop.hom) :
    Function.Injective (rootsMap n p i hi).coeff := by
  intro x y he
  apply rootUnit_injective n T
  apply Units.map_injective (f := i.appTop.hom.toMonoidHom) h
  rw [← rootUnit_pull n p i hi,← rootUnit_pull n p i hi,he]

theorem root_from_unit (p : Y ⟶ X) (i : V.left ⟶ T.left)
    (hi : i ≫ T.hom = V.hom ≫ p) (h : Function.Injective i.appTop.hom)
    (x : Sec (rootsOfUnity Y n) V) (u : Γ(T.left,⊤)ˣ)
    (hu : Units.map i.appTop.hom.toMonoidHom u = rootUnit n x) :
    ∃ z, (rootsMap n p i hi).coeff z = x := by
  have he : u ^ n = 1 := by
    apply Units.map_injective (f := i.appTop.hom.toMonoidHom) h
    rw [map_pow,hu,rootUnit_pow,map_one]
  obtain ⟨z,hz⟩ := of_rootUnit (T := T) n u he
  exact ⟨z,rootUnit_injective n V (by rw [rootUnit_pull,hz,hu])⟩

theorem member_coeff {k : Type} [Field k] [CharZero k] (p : X ⟶ space k) (i : Y ⟶ X)
    [IsProper p] [GeometricallyIntegral p] [IsProper (i ≫ p)] [GeometricallyIntegral (i ≫ p)]
    (E : Level k) : Function.Bijective (memberMap p n i E).coeff := by
  have h := member_global_bijective p i E
  refine ⟨root_injective n i _ _ h.1,fun x => ?_⟩
  obtain ⟨u,hu⟩ := (Units.map_bijective
    (f := (LocalBaseChange.map E i p).appTop.hom.toMonoidHom) h).2 (rootUnit n x)
  exact root_from_unit n i _ _ h.1 x u hu

end
end ConjectureE.SheafLift
