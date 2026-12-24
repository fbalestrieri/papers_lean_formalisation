import ConjectureE.SheafLift.TorsorChange
import ConjectureE.SheafLift.CyclicBrauer

/-! # Split and connected fibres over the same number field -/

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

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} {T : X.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)} {i : T ⟶ Brauer.topTest X}

theorem finite_extension_etale (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] : Etale (spec (algebraMap F K)) := by
  haveI : Algebra.Etale F K :=
    ⟨Algebra.FormallyEtale.of_isSeparable F K,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  exact etale_spec F K

namespace Cyclic
attribute [local instance] field_etale
variable {n : ℕ} [NeZero n] {s : Label n → (T ⟶ T)}

theorem infinite_after_extension {F E : Type} [Field F] [NumberField F] [Algebra k F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    (t : Torsor i s) (p : X ⟶ space k) (hn : 1 < n)
    (j : space E ⟶ T.left) (x : space F ⟶ X) (y : space F ⟶ T.left)
    (e : Gal(E/F) ≃* Label n)
    (hj : j ≫ T.hom = spec (algebraMap F E) ≫ x)
    (hx : x ≫ p = fieldExtensionMap F) (hy : x ≫ p = y ≫ T.hom ≫ p)
    (he : ∀ g, j ≫ (s (e g)).left = spec g.toAlgHom.toRingHom ≫ j) :
    Infinite (ModuloConstants (extensionStructure F p)) := by
  let f := extensionProjection F p
  let q := extensionStructure F p
  haveI : Etale (fieldExtensionMap (K := k) F) := finite_extension_etale k F
  haveI : Etale f := inferInstanceAs (Etale (pullback.fst p (fieldExtensionMap F)))
  let x' : space F ⟶ scalarExtension F p := pullback.lift x (𝟙 _) (hx.trans (Category.id_comp _).symm)
  let y' : space F ⟶ scalarExtension F p := pullback.lift (y ≫ T.hom) (𝟙 _)
    ((Category.assoc ..).trans (hy.symm.trans (hx.trans (Category.id_comp _).symm)))
  have xf : x' ≫ f = x := pullback.lift_fst ..
  have xq : x' ≫ q = 𝟙 _ := pullback.lift_snd ..
  have yf : y' ≫ f = y ≫ T.hom := pullback.lift_fst ..
  have yq : y' ≫ q = 𝟙 _ := pullback.lift_snd ..
  let B := etaleBaseChange f
  let g := spec (algebraMap F E)
  have je : j ≫ T.hom = (g ≫ x') ≫ f := by rw [Category.assoc,xf]; exact hj
  let j' := pullback.lift _ _ je
  have eq (a : Gal(E/F)) : j' ≫ (B.map (s (e a))).left = (onField F E a).left ≫ j' := by
    apply pullback.hom_ext
    · have h : (B.map (s (e a))).left ≫ pullback.fst T.hom f =
          pullback.fst T.hom f ≫ (s (e a)).left := (etaleBaseChange_square f _).w.symm
      rw [Category.assoc,h,← Category.assoc,Category.assoc (onField F E a).left]
      unfold j'
      rw [pullback.lift_fst]
      exact he a
    · have h : (B.map (s (e a))).left ≫ pullback.snd T.hom f = pullback.snd T.hom f :=
        MorphismProperty.Over.w _
      have h' : (onField F E a).left ≫ g = g := MorphismProperty.Over.w _
      rw [Category.assoc,h,Category.assoc]
      unfold j'
      rw [pullback.lift_snd,← Category.assoc,h']
  exact infinite_quotient q hn (t.change f) (pullback.lift y y' yf.symm)
    (by rw [← Category.assoc]; exact (congrArg (· ≫ q) (pullback.lift_snd ..)).trans yq)
    x' xq j' (pullback.lift_snd ..) e eq

end Cyclic

end
end ConjectureE.SheafLift
