import Transfer.SymmetricMarkedSection
import Transfer.SymmetricUnramified

/-! # Descent of generation by trace along a section

The projection of configurations is defined where projected points are
distinct. Its section is defined on the whole configuration open of X.
All pullbacks below are taken after extension of scalars.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer.SymmetricTrace
open ZeroCycle Adelic Brauer GeometricModels SheafLift BrauerGeometry.Trace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X T : Scheme.{0}} {p : X ⟶ space k} {r : T ⟶ space k}

private theorem generates_of_section {Y Z V : Scheme.{0}} {s : Y ⟶ space k}
    {t : Z ⟶ space k} (D : FlatDiagram s p) (E : FlatDiagram t r)
    (hs : Variety s) [CharZero k] [Nonempty V] (j : V ⟶ Y) [IsOpenImmersion j]
    (a : V ⟶ Z) (ha : a ≫ t = j ≫ s) (e : X ⟶ T)
    (lift : ∀ z : Br Y, ∃ c : Br Z, brauerPullback a c = brauerPullback j z)
    (trace : ∀ w : Br T, brauerPullback a (E.trace w) =
      brauerPullback j (D.trace (brauerPullback e w)))
    (gen : E.Generates) : D.Generates := by
  haveI := hs.integral s
  haveI := hs.smooth
  intro b
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (Br₀ s) b
  obtain ⟨c,hc⟩ := lift z
  obtain ⟨w,hw⟩ := gen (modConstants t c)
  change modConstants t (E.trace w) = modConstants t c at hw
  have h : modConstants t (E.trace w - c) = 0 := by rw [map_sub,hw,sub_self]
  obtain ⟨d,hd⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
  refine ⟨brauerPullback e w,?_⟩
  change modConstants s (D.trace (brauerPullback e w)) = modConstants s z
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨d,open_brauer_injective s j ?_⟩
  rw [map_sub,← trace,← hc,← map_sub,← hd,← AddMonoidHom.comp_apply,
    ← brauerPullback_comp,← AddMonoidHom.comp_apply,← brauerPullback_comp,ha]

attribute [local instance] MvPolynomial.gradedAlgebra
variable [NumberField k] [IsProper p] [IsProper r] {σ τ : Type}
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    {j : T ⟶ Proj (MvPolynomial.homogeneousSubmodule τ k)} [IsClosedImmersion j]
    {m : ℕ} {l : Fin m}
    (M : MarkedResolution p i l) (N : MarkedResolution r j l)
    (hp : Variety p) (hr : Variety r)
local notation "C" => configurationStructure p (i := i) (Fin m)
local notation "C'" => configurationStructure r (i := j) (Fin m)
variable (hw : Nonempty (globalConfiguration p (i := i) (Fin m)).toScheme)
    (hw' : Nonempty (globalConfiguration r (i := j) (Fin m)).toScheme)

include hp hr hw hw' in
theorem retract_generation_over (v : T ⟶ X) (hv : v ≫ p = r)
    (e : X ⟶ T) (he : e ≫ v = 𝟙 X) (hz : FirstZeros r)
    (L : Type) [Field L] [Algebra k L] [Module.Finite k L]
    (gen : (N.diagram.extend L).Generates) : (M.diagram.extend L).Generates := by
  haveI : NumberField L := NumberField.of_module_finite k L
  obtain ⟨B,u,hu,f,a,b,hf,ha,hb,hp'⟩ :=
    projected_configuration M N hp hr hw hw' v hv e he
  haveI : Mono e := mono_of_mono_fac he
  haveI : Nonempty B := ⟨a hw.some⟩
  let d := u ≫ C'
  have had : a ≫ d = C := by rw [show d = u ≫ C' from rfl,← hf,← Category.assoc,ha,Category.id_comp]
  have hae : (a ≫ u) ≫ C' = C := (Category.assoc ..).trans had
  have eh : e ≫ r = p := by rw [← hv,← Category.assoc,he,Category.id_comp]
  obtain ⟨c,hc,hc'⟩ := evaluation_square M N hp hr hw hw' e eh (a ≫ u) hae b hb hp'
  let uL := extendMap L d (C') u rfl
  let fL := extendMap L d (C) f hf
  let aL := extendMap L (C) d a had
  let jL := extendMap L (C) M.s M.o M.ho
  let jL' := extendMap L (C') N.s N.o N.ho
  let eL := extendMap L p r e eh
  haveI : IsOpenImmersion uL := MorphismProperty.of_isPullback
    (extendMap_square L d (C') u rfl).flip hu
  haveI : IsOpenImmersion jL := MorphismProperty.of_isPullback
    (extendMap_square L (C) M.s M.o M.ho).flip inferInstance
  haveI : IsOpenImmersion jL' := MorphismProperty.of_isPullback
    (extendMap_square L (C') N.s N.o N.ho).flip inferInstance
  haveI := nonempty_extended d L
  haveI := nonempty_extended (C) L
  have hM := ProjectiveSpace.variety_extension M.s M.variety (toBase k L)
  have hN := ProjectiveSpace.variety_extension N.s N.variety (toBase k L)
  have af : aL ≫ fL = 𝟙 _ := by
    unfold aL fL
    apply pullback.hom_ext
    · change _ ≫ ZeroCycle.projection L (C) = _ ≫ ZeroCycle.projection L (C)
      rw [Category.assoc,extendMap_fst,← Category.assoc,extendMap_fst,Category.assoc,
        ha,Category.comp_id,Category.id_comp]
    · change _ ≫ structureMap L (C) = _ ≫ structureMap L (C)
      rw [Category.assoc,extendMap_snd,extendMap_snd,Category.id_comp]
  refine generates_of_section (M.diagram.extend L) (N.diagram.extend L) hM jL
    (aL ≫ uL ≫ jL') ?_ eL ?_ ?_ gen
  · unfold aL uL jL' jL
    rw [Category.assoc,Category.assoc,extendMap_snd,extendMap_snd,extendMap_snd,extendMap_snd]
  · intro z
    have H : (fL ≫ jL) ≫ structureMap L M.s = (uL ≫ jL') ≫ structureMap L N.s := by
      unfold fL uL jL' jL
      rw [Category.assoc,Category.assoc,extendMap_snd,extendMap_snd,extendMap_snd,extendMap_snd]
    obtain ⟨w,hw⟩ := Symmetric.pull_rational (structureMap L N.s) hN
      (Symmetric.first_extend (Symmetric.first_marked N hr hz hw')) (uL ≫ jL')
      (structureMap L M.s) (fL ≫ jL) H z
    refine ⟨w,?_⟩
    rw [brauerPullback_comp aL,AddMonoidHom.comp_apply,hw,← AddMonoidHom.comp_apply,
      ← brauerPullback_comp,← Category.assoc,af,Category.id_comp]
  · intro w
    have hau : aL ≫ uL = extendMap L (C) (C') (a ≫ u) hae :=
      (Symmetric.extend_comp (L := L) a had u rfl).symm
    rw [← Category.assoc,hau,brauerPullback_comp,AddMonoidHom.comp_apply]
    unfold jL' jL
    rw [Symmetric.trace_configuration_over,Symmetric.trace_configuration_over]
    exact Symmetric.trace_cartesian (Symmetric.configurationDiagram r (i := j) l)
      (Symmetric.configurationDiagram p (i := i) l) e eh (a ≫ u) hae c hc hc' w

end
end ConjectureE.Transfer.SymmetricTrace
