import ConjectureE.SheafLift.ChartComparison

/-! # Descent of sections of roots of unity to finite levels -/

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

theorem pushout_generation {R A B C : CommRingCat.{0}} {g : R ⟶ A} {h : R ⟶ B}
    {a : A ⟶ C} {b : B ⟶ C} (sq : IsPushout g h a b) (D : Subring C)
    (ha : ∀ x, a.hom x ∈ D) (hb : ∀ x, b.hom x ∈ D) (z : C) : z ∈ D := by
  let u := CommRingCat.ofHom (a.hom.codRestrict D ha)
  let v := CommRingCat.ofHom (b.hom.codRestrict D hb)
  let t := CommRingCat.ofHom D.subtype
  have he : g ≫ u = h ≫ v := CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext
    (ConcreteCategory.congr_hom sq.w x))
  let r := sq.desc u v he
  have e : r ≫ t = 𝟙 C := by
    apply sq.hom_ext
    · rw [← Category.assoc,sq.inl_desc,Category.comp_id]; rfl
    · rw [← Category.assoc,sq.inr_desc,Category.comp_id]; rfl
  have h : (r.hom z).val = z := ConcreteCategory.congr_hom e z
  exact h ▸ (r.hom z).property

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} {E F : Level k}

namespace ChartAt
variable (C : ChartAt p E)

def functions (u : Set.Ici E) : Subring Γ(C.V.left,⊤) :=
  (C.up u.property).g.appTop.hom.range

theorem functions_mono : Monotone C.functions := by
  rintro ⟨F,hF⟩ ⟨L,hL⟩ h x ⟨t,rfl⟩
  obtain ⟨f,hf⟩ := C.higher hF h
  refine ⟨f.appTop.hom t,?_⟩
  change (f.appTop ≫ (C.up hL).g.appTop).hom t = (C.up hF).g.appTop.hom t
  rw [← Scheme.Hom.comp_appTop,hf]
  rfl

theorem low_mem (x : Γ(C.T.left,⊤)) :
    C.g.appTop.hom x ∈ ⨆ u, C.functions u := by
  apply (le_iSup C.functions (⟨E,le_refl E⟩ : Set.Ici E))
  refine ⟨(C.back le_rfl).left.appTop.hom x,?_⟩
  change ((C.back le_rfl).left.appTop ≫ (C.extendMap le_rfl).appTop).hom x = _
  rw [← Scheme.Hom.comp_appTop,C.extend_back]

theorem constant_mem [CharZero k] (x : Γ(space (AlgebraicClosure k),⊤)) :
    (C.V.hom ≫ geometricStructure p).appTop.hom x ∈ ⨆ u, C.functions u := by
  let Ω := AlgebraicClosure k
  haveI : IsGalois k Ω := { }
  obtain ⟨t,rfl⟩ := (Scheme.ΓSpecIso (.of Ω)).symm.commRingCatIsoToRingEquiv.surjective x
  let F : Level k := E ⊔ FiniteGaloisIntermediateField.adjoin k ({(t : Ω)} : Set Ω)
  have he : E ≤ F := le_sup_left
  have ht : (t : Ω) ∈ F.toIntermediateField :=
    (show (FiniteGaloisIntermediateField.adjoin k ({(t : Ω)} : Set Ω)).toIntermediateField ≤
      F.toIntermediateField from le_sup_right)
      (FiniteGaloisIntermediateField.subset_adjoin k _ (Set.mem_singleton t))
  apply (le_iSup C.functions (⟨F,he⟩ : Set.Ici E))
  exact ⟨scalar (C.up he).a ⟨t,ht⟩,scalar_natural _ _ _ _ (C.up he).cart.w _⟩

theorem finite_function [CharZero k] [IsAffine C.T.left] (x : Γ(C.V.left,⊤)) :
    ∃ (F : Level k) (h : E ≤ F) (z : Γ((C.up h).T.left,⊤)), (C.up h).g.appTop.hom z = x := by
  have H := pushout_generation (isPushout_appTop_of_isPullback C.cart) (⨆ u, C.functions u)
    C.low_mem C.constant_mem x
  obtain ⟨⟨F,h⟩,z,hz⟩ := (Subring.mem_iSup_of_directed C.functions_mono.directed_le).mp H
  exact ⟨F,h,z,hz⟩

theorem finite_root [CharZero k] [IsAffine C.T.left] {n : ℕ} (hn : 0 < n)
    (x : Sec (rootsOfUnity _ n) C.V) :
    ∃ (F : Level k) (h : E ≤ F) (z : Sec (rootsOfUnity _ n) (C.up h).T),
      ((C.up h).map n).coeff z = x := by
  obtain ⟨F,h,u,hu⟩ := C.finite_function (rootUnit n x)
  have hi := app_injective (C.up h).g
  have he : u ^ n = 1 := by
    apply hi
    rw [map_pow,hu,map_one,← Units.val_pow_eq_pow_val,rootUnit_pow]
    rfl
  have hunit := IsUnit.of_pow_eq_one he hn.ne'
  exact ⟨F,h,root_from_unit n (geometricProjection p) (C.up h).g (C.up h).cross hi x
    hunit.unit (Units.ext hu)⟩

end ChartAt

end
end ConjectureE.SheafLift
