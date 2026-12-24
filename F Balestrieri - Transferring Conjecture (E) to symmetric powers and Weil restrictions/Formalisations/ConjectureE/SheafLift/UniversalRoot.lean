import ConjectureE.SheafLift.KummerCoordinates

/-! # The universal unit root and its uniqueness on the small étale site -/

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

variable {X Y S : Scheme.{0}} {U V R : X.Etale}

namespace KummerChart
open KummerCover

abbrev coord {A : CommRingCat.{0}} (f : X ⟶ Spec A) := (Scheme.ΓSpecIso A).inv ≫ f.appTop

theorem coord_nat {A B : CommRingCat.{0}} (i : A ⟶ B) (f : X ⟶ Spec B) :
    coord (f ≫ Spec.map i) = i ≫ coord f := by
  have he : (Scheme.ΓSpecIso A).inv ≫ (Spec.map i).appTop = i ≫ (Scheme.ΓSpecIso B).inv := by
    apply (cancel_mono (Scheme.ΓSpecIso B).hom).mp
    rw [Category.assoc,Scheme.ΓSpecIso_naturality,Category.assoc,
      Iso.inv_hom_id,Iso.inv_hom_id_assoc,Category.comp_id]
  rw [coord,coord,Scheme.Hom.comp_appTop,← Category.assoc,he,Category.assoc]

theorem coord_toSpec (f : Y ⟶ S) : coord (f ≫ S.toSpecΓ) = f.appTop := by
  rw [coord,Scheme.Hom.comp_appTop,Scheme.toSpecΓ_appTop,Iso.inv_hom_id_assoc]

theorem coord_spec (f : Y ⟶ X) {A : CommRingCat.{0}} (g : X ⟶ Spec A) :
    coord (f ≫ g) = coord g ≫ f.appTop := by
  rw [coord,coord,Scheme.Hom.comp_appTop,Category.assoc]

theorem root_scheme (S : Scheme.{0}) (n : ℕ) (hn : IsUnit (n : Γ(S,⊤))) (u : Γ(S,⊤)ˣ) :
    ∃ (T : Scheme.{0}) (l : T ⟶ S) (_ : IsFinite l) (_ : Etale l) (_ : Surjective l)
      (w : Γ(T,⊤)ˣ), w ^ n = Units.map l.appTop.hom.toMonoidHom u ∧
        ∀ {Y : Scheme.{0}} (f : Y ⟶ S) (v : Γ(Y,⊤)ˣ),
          v ^ n = Units.map f.appTop.hom.toMonoidHom u →
          ∃! a : Y ⟶ T, a ≫ l = f ∧ Units.map a.appTop.hom.toMonoidHom w = v := by
  cases subsingleton_or_nontrivial Γ(S,⊤) with
  | inl h =>
    refine ⟨S,𝟙 _,inferInstance,inferInstance,inferInstance,1,Subsingleton.elim _ _,?_⟩
    intro Y f v _
    haveI : Subsingleton Γ(Y,⊤) := (f.appTop.hom).codomain_trivial
    exact ⟨f,⟨Category.comp_id _,Subsingleton.elim _ _⟩,fun a ha =>
      (Category.comp_id a).symm.trans ha.1⟩
  | inr h =>
    let A := AdjoinRoot (equation n u)
    let i : Γ(S,⊤) ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap _ A)
    let g := Spec.map i
    obtain ⟨hfin,het,hs⟩ := finite_etale_surjective n hn u
    haveI : IsFinite g := hfin
    haveI : Etale g := het
    haveI : Surjective g := hs
    let l := pullback.fst S.toSpecΓ g
    let b := pullback.snd S.toSpecΓ g
    let w := Units.map (coord b).hom.toMonoidHom (unitRoot n hn u)
    have hf : i ≫ coord b = l.appTop := by
      rw [← coord_nat,show b ≫ Spec.map i = l ≫ S.toSpecΓ from pullback.condition.symm,coord_toSpec]
    refine ⟨_,l,inferInstanceAs (IsFinite (pullback.fst _ g)),inferInstanceAs (Etale (pullback.fst _ g)),
      inferInstanceAs (Surjective (pullback.fst _ g)),w,?_,?_⟩
    · dsimp only [w]
      rw [← map_pow,unitRoot_power,← hf]
      rfl
    intro Y f v hv
    have e : Polynomial.eval₂ f.appTop.hom v.val (equation n u) = 0 := by
      rw [equation,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
        Polynomial.eval₂_C,sub_eq_zero,← Units.val_pow_eq_pow_val,hv]
      rfl
    let j : CommRingCat.of A ⟶ Γ(Y,⊤) := CommRingCat.ofHom (AdjoinRoot.lift _ _ e)
    let r : Y ⟶ Spec (.of A) := (ΓSpec.adjunction.homEquiv Y (op _)) j.op
    have hr : coord r = j := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv j
    have ei : i ≫ j = f.appTop := CommRingCat.hom_ext (RingHom.ext fun _ => AdjoinRoot.lift_of e)
    have er : f ≫ S.toSpecΓ = r ≫ g := by
      apply ext_to_Spec
      change coord (f ≫ S.toSpecΓ) = coord (r ≫ Spec.map i)
      rw [coord_toSpec,coord_nat,hr,ei]
    let a := pullback.lift f r er
    have ea : a ≫ b = r := pullback.lift_snd ..
    refine ⟨a,⟨pullback.lift_fst ..,?_⟩,?_⟩
    · apply Units.ext
      change (coord b ≫ a.appTop).hom (unitRoot n hn u).val = v.val
      rw [← coord_spec,ea,hr,unitRoot_val]
      exact AdjoinRoot.lift_root e
    rintro a' ⟨ha',hv'⟩
    apply pullback.hom_ext
    · exact ha'.trans (pullback.lift_fst ..).symm
    rw [pullback.lift_snd]
    apply ext_to_Spec
    change coord (a' ≫ b) = coord r
    rw [coord_spec,hr]
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · exact congrArg CommRingCat.Hom.hom (show i ≫ coord b ≫ a'.appTop = i ≫ j by
        rw [← Category.assoc,hf,← Scheme.Hom.comp_appTop,ha',ei])
    have ev := congrArg Units.val hv'
    change (coord b ≫ a'.appTop).hom (unitRoot n hn u).val = v.val at ev
    rw [unitRoot_val] at ev
    exact ev.trans (AdjoinRoot.lift_root e).symm

theorem n_unit {k : Type} [Field k] [CharZero k] (p : X ⟶ space k) {n : ℕ} (hn : 0 < n) :
    IsUnit (n : Γ(X,⊤)) := by
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne' :
    (n : k) ≠ 0)).map (scalar p)

theorem power_unit (V : X.Etale) (n : ℕ) (u : Γ(V.left,⊤)ˣ) :
    unitSection X V (u ^ n) = n • unitSection X V u :=
  map_nsmul (sectionsUnits V) n (Additive.ofMul u)

theorem root_test (U : X.Etale) (n : ℕ) (hn : IsUnit (n : Γ(U.left,⊤))) (a : Sec (G X) U) :
    ∃ (T : X.Etale) (l : T ⟶ U) (_ : IsFinite l.left) (_ : Surjective l.left)
      (w : Sec (G X) T), n • w = res _ l a ∧
        ∀ {V : X.Etale} (f : V ⟶ U) (v : Sec (G X) V), n • v = res _ f a →
          ∃! c : V ⟶ T, c ≫ l = f ∧ res _ c w = v := by
  obtain ⟨u,rfl⟩ := (show Function.Surjective (unitSection X U) from (sectionsUnits U).surjective) a
  obtain ⟨Y,g,hg,het,hs,w,hw,h⟩ := root_scheme U.left n hn u
  let T : X.Etale := MorphismProperty.Over.mk ⊤ (g ≫ U.hom) (inferInstance : Etale (g ≫ U.hom))
  let l : T ⟶ U := MorphismProperty.Over.homMk g rfl
  refine ⟨T,l,hg,hs,unitSection X T w,?_,?_⟩
  · rw [← power_unit]
    exact (congrArg (unitSection X T) hw).trans (map_unitSection l u).symm
  intro V f v hv
  obtain ⟨v,rfl⟩ := (show Function.Surjective (unitSection X V) from (sectionsUnits V).surjective) v
  have e : v ^ n = Units.map f.left.appTop.hom.toMonoidHom u := by
    apply (show Function.Injective (unitSection X V) from (sectionsUnits V).injective)
    rw [power_unit,hv]
    exact map_unitSection _ _
  obtain ⟨b,⟨hb,hv'⟩,uniq⟩ := h f.left v e
  have he : b ≫ T.hom = V.hom := by
    change b ≫ g ≫ U.hom = V.hom
    rw [← Category.assoc,hb,MorphismProperty.Over.w]
  let c : V ⟶ T := MorphismProperty.Over.homMk b he
  refine ⟨c,⟨MorphismProperty.Over.Hom.ext hb,
    (map_unitSection c w).trans (congrArg (unitSection X V) hv')⟩,?_⟩
  rintro d ⟨hd,hv''⟩
  apply MorphismProperty.Over.Hom.ext
  apply uniq d.left
  exact ⟨congrArg (fun m => m.left) hd,(show Function.Injective (unitSection X V) from
    (sectionsUnits V).injective) ((map_unitSection d w).symm.trans hv'')⟩

end KummerChart

end
end ConjectureE.SheafLift
