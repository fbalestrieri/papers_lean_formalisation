import Transfer.WeilAxisSection
import Transfer.WeilKummerCoordinates

/-! # Conjugate coordinate sections for the single Weil map

For every embedding of the auxiliary splitting field over K, the section
projects to the identity in the distinguished geometric coordinate.
Every other projection is constant. These facts identify the pullback of
a trace and give independence of the embedding on second Kummer groups.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Weil.Kummer
open SheafLift SheafLift.Third SheafLift.RootTrace Infinitesimal Brauer
open ConjectureE.Weil ProjectiveWeil WeilEvaluation
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Axis.Section

variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E]
    [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    {X R : Scheme.{0}} {q : R ⟶ space k} {p : X ⟶ space K}
    {ε : scalarExtension K q ⟶ X}
    (hε : ε ≫ p = extensionStructure K q) (s : Section E q p ε)

local notation "Ω" => AlgebraicClosure K
local notation "a₀" => IsScalarTower.toAlgHom k K Ω
local notation "d₀" => IsScalarTower.toAlgHom k K E
local notation "π" => (fun b : K →ₐ[k] Ω => ConjectureE.Weil.geometricProjection q p ε hε b)

def geometric (a : E →ₐ[K] Ω) : geometricSpace p ⟶ scalarExtension Ω q :=
  pullback.lift (scalarMap p a ≫ s.f) (geometricStructure p) (by
    rw [Category.assoc,s.overBase,← Category.assoc,scalarMap_snd,Category.assoc,
      show spec a.toRingHom ≫ fieldExtensionMap E = fieldExtensionMap (K := k) Ω from
        spec_over (a.restrictScalars k)])

omit [CharZero k] in
theorem geometric_fst (a : E →ₐ[K] Ω) :
    s.geometric a ≫ extensionProjection Ω q = scalarMap p a ≫ s.f :=
  pullback.lift_fst ..

omit [CharZero k] in
theorem geometric_snd (a : E →ₐ[K] Ω) :
    s.geometric a ≫ extensionStructure Ω q = extensionStructure Ω p :=
  pullback.lift_snd ..

omit [CharZero k] [Algebra K E] [IsScalarTower k K E] in
theorem comp_fieldMap (a : E →ₐ[k] Ω) (d : K →ₐ[k] E) :
    spec a.toRingHom ≫ fieldMap d = fieldMap (a.comp d) :=
  spec_comp d.toRingHom a.toRingHom

omit [CharZero k] in
theorem at_conjugate (a : E →ₐ[K] Ω) (d : K →ₐ[k] E) :
    s.geometric a ≫ pointAt q ((a.restrictScalars k).comp d) =
      scalarMap p a ≫ atEmbedding q (extensionStructure E p) s.f s.overBase d := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ extensionProjection K q = (_ ≫ _) ≫ extensionProjection K q
    rw [Category.assoc,pointAt_projection,geometric_fst,Category.assoc,atEmbedding_fst]
  · change (_ ≫ _) ≫ extensionStructure K q = (_ ≫ _) ≫ extensionStructure K q
    rw [Category.assoc,pointAt_structure,← Category.assoc,geometric_snd,
      Category.assoc (scalarMap p a),atEmbedding_snd,← Category.assoc (scalarMap p a),
      scalarMap_snd,Category.assoc,← comp_fieldMap]
    rfl

omit [CharZero k] in
theorem fixed_embedding (a : E →ₐ[K] Ω) : (a.restrictScalars k).comp d₀ = a₀ :=
  AlgHom.ext fun x => a.commutes x

omit [CharZero k] in
theorem geometric_fixed (a : E →ₐ[K] Ω) : s.geometric a ≫ π a₀ = 𝟙 (geometricSpace p) := by
  have ha := s.at_conjugate a d₀
  rw [fixed_embedding] at ha
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ forgetFactor p a₀ = 𝟙 _ ≫ forgetFactor p a₀
    rw [Category.assoc,geometricProjection_fst,← Category.assoc,ha,Category.assoc,
      s.fixed,scalarMap_fst,Category.id_comp]
    rfl
  · change (_ ≫ _) ≫ factorStructure p a₀ = 𝟙 _ ≫ factorStructure p a₀
    rw [Category.assoc,geometricProjection_snd,geometric_snd,Category.id_comp]
    rfl

variable [Module.Finite k K] [Normal k E] {n : ℕ}

omit [CharZero k] in
theorem geometric_other (a : E →ₐ[K] Ω) :
    OffAxis π a₀ (geometricStructure p) (s.geometric a) := by
  intro b hb
  obtain ⟨d,rfl⟩ := Axis.through (a.restrictScalars k) b
  obtain ⟨z,hz,hf⟩ := s.other d (by rintro rfl; exact hb (fixed_embedding a))
  have h : (spec a.toRingHom ≫ z) ≫ p = 𝟙 _ ≫ fieldMap ((a.restrictScalars k).comp d) := by
    rw [Category.assoc,hz,Category.id_comp]
    exact comp_fieldMap (a.restrictScalars k) d
  let y := pullback.lift _ _ h
  refine ⟨y,?_⟩
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ forgetFactor p _ = (_ ≫ y) ≫ pullback.fst _ _
    rw [Category.assoc,geometricProjection_fst,← Category.assoc,at_conjugate,
      Category.assoc,hf,← Category.assoc,scalarMap_snd,Category.assoc,Category.assoc,
      pullback.lift_fst]
  · change (_ ≫ _) ≫ factorStructure p _ = (_ ≫ y) ≫ pullback.snd _ _
    rw [Category.assoc,geometricProjection_snd,geometric_snd,Category.assoc,pullback.lift_snd,
      Category.comp_id]

omit [CharZero k] in
theorem same (surj : Function.Surjective (pullSum π n)) (a b : E →ₐ[K] Ω) (z : H R n 2) :
    rootsPullback (scalarMap p a ≫ s.f) n 2 z = rootsPullback (scalarMap p b ≫ s.f) n 2 z := by
  rw [← s.geometric_fst a,← s.geometric_fst b,← pull_comp,← pull_comp]
  exact axes_agree π a₀ (geometricStructure p) _ _
    (s.geometric_other hε a) (s.geometric_other hε b)
    ((s.geometric_fixed hε a).trans (s.geometric_fixed hε b).symm) surj _

include hε in
theorem extract (a : E →ₐ[K] Ω) (x : H X n 2) (c : H (space k) n 2) :
    rootsPullback (scalarMap p a ≫ s.f) n 2
      (transferRoots q ε n x - rootsPullback q n 2 c) = geomRestriction p n x := by
  have hc : (scalarMap p a ≫ s.f) ≫ q =
      geometricStructure p ≫ fieldExtensionMap (K := k) Ω := by
    rw [Category.assoc,s.overBase,← Category.assoc,scalarMap_snd,Category.assoc,
      show spec a.toRingHom ≫ fieldExtensionMap E = fieldExtensionMap (K := k) Ω from
        spec_over (a.restrictScalars k)]
  rw [map_sub,pull_comp,hc,constant_zero,sub_zero,← s.geometric_fst,← pull_comp,
    split_transferRoots q p ε hε,axis_sum _ _ _ _ (s.geometric_other hε a),
    s.geometric_fixed,rootsPullback_id]
  rfl

end Axis.Section
end
end ConjectureE.Transfer.Weil.Kummer
