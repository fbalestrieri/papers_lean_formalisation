import ConjectureE.SheafLift.GaloisLevels

/-! # Global functions on proper geometrically integral varieties -/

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

variable {k L : Type} [Field k] [Field L] {X Y : Scheme.{0}} (p : X ⟶ space k)

abbrev scalar (p : X ⟶ space k) : k →+* Γ(X,⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom

theorem scalar_natural (q : Y ⟶ space L) (i : Y ⟶ X) (f : k →+* L)
    (e : i ≫ p = q ≫ spec f) (x : k) :
    i.appTop.hom (scalar p x) = scalar q (f x) := by
  have H : ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) ≫ i.appTop =
      CommRingCat.ofHom f ≫ (Scheme.ΓSpecIso (.of L)).inv ≫ q.appTop := by
    rw [Category.assoc,← Scheme.Hom.comp_appTop,e,Scheme.Hom.comp_appTop,
      ← Category.assoc,← Category.assoc,Scheme.ΓSpecIso_inv_naturality]
  exact ConcreteCategory.congr_hom H x

theorem scalar_closed [IsAlgClosed k] [IsProper p] [AlgebraicGeometry.IsIntegral X] :
    Function.Surjective (scalar p) := by
  letI : Field Γ(X,⊤) := (isField_of_universallyClosed k p).toField
  letI := (scalar p).toAlgebra
  have hf : (scalar p).Finite := (finite_appTop_of_universallyClosed k p).comp
    (RingHom.Finite.of_surjective _ (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  haveI : Module.Finite k Γ(X,⊤) := hf
  intro x
  have hx : x ∈ (⊤ : IntermediateField k Γ(X,⊤)) := trivial
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (⊤ : IntermediateField k Γ(X,⊤)),IntermediateField.mem_bot] at hx
  exact hx

theorem scalar_bijective [CharZero k] [IsProper p] [GeometricallyIntegral p] :
    Function.Bijective (scalar p) := by
  haveI : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
  let Ω := AlgebraicClosure k
  haveI : IsGalois k Ω := { }
  let Y := scalarExtension Ω p
  let q := extensionStructure Ω p
  let r := extensionProjection Ω p
  haveI : AlgebraicGeometry.IsIntegral Y :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := p))
      Ω (fieldExtensionMap Ω)
  haveI : IsProper q := inferInstanceAs (IsProper (pullback.snd p (fieldExtensionMap Ω)))
  letI : Field Γ(X,⊤) := (isField_of_universallyClosed k p).toField
  refine ⟨(scalar p).injective,fun x => ?_⟩
  obtain ⟨t,ht⟩ := scalar_closed q (r.appTop.hom x)
  have h (g : Gal(Ω/k)) : g t = t := by
    let a := scalarAutomorphism p g
    apply (scalar q).injective
    have H := scalar_natural q q a g.toAlgHom.toRingHom (pullback.lift_snd ..) t
    change a.appTop.hom (scalar q t) = scalar q (g t) at H
    rw [← H,ht]
    change (r.appTop ≫ a.appTop).hom x = r.appTop.hom x
    rw [← Scheme.Hom.comp_appTop,show a ≫ r = r from scalarAutomorphism_projection p g]
  obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed t).mpr h
  refine ⟨u,r.appTop.hom.injective ?_⟩
  rw [scalar_natural p q r (algebraMap k Ω) pullback.condition,hu,ht]

theorem global_bijective [CharZero k] [IsProper p] [GeometricallyIntegral p]
    (q : Y ⟶ space k) [IsProper q] [GeometricallyIntegral q]
    (a : Y ⟶ X) (e : a ≫ p = q) : Function.Bijective a.appTop.hom := by
  have he (t : k) : a.appTop.hom (scalar p t) = scalar q t := by
    change (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) ≫ a.appTop).hom t = _
    rw [Category.assoc,← Scheme.Hom.comp_appTop,e]
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := (scalar_bijective p).2 x
    obtain ⟨y,rfl⟩ := (scalar_bijective p).2 y
    rw [he,he] at h
    exact congrArg (scalar p) ((scalar_bijective q).1 h)
  intro x
  obtain ⟨t,rfl⟩ := (scalar_bijective q).2 x
  exact ⟨_,he t⟩

theorem member_global_bijective [CharZero k] [IsProper p] [GeometricallyIntegral p]
    (i : Y ⟶ X) [IsProper (i ≫ p)] [GeometricallyIntegral (i ≫ p)] (E : Level k) :
    Function.Bijective (LocalBaseChange.map E i p).appTop.hom := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : IsProper (extensionStructure E p) := inferInstanceAs (IsProper (pullback.snd p (fieldExtensionMap E)))
  haveI : IsProper (extensionStructure E (i ≫ p)) :=
    inferInstanceAs (IsProper (pullback.snd (i ≫ p) (fieldExtensionMap E)))
  haveI : GeometricallyIntegral (extensionStructure E p) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd p (fieldExtensionMap E)))
  haveI : GeometricallyIntegral (extensionStructure E (i ≫ p)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd (i ≫ p) (fieldExtensionMap E)))
  exact global_bijective (extensionStructure E p) (extensionStructure E (i ≫ p))
    _ (LocalBaseChange.map_structure E i p)

end
end ConjectureE.SheafLift
