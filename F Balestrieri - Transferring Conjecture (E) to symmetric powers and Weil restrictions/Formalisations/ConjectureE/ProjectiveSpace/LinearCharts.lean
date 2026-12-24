import ConjectureE.ProjectiveSpace.ProjectiveCriterion
import ConjectureEGeometry.GlobalQuotient

/-! # The ratio equations of linear projective charts -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open ConjectureEGeometry SymmetricPowerCharts
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {K σ : Type} [Field K] {X : Scheme.{0}}
local notation "G" => MvPolynomial.homogeneousSubmodule σ K

abbrev LinearForm (σ K : Type) [Field K] := MvPolynomial.homogeneousSubmodule σ K 1

variable (f g h : LinearForm σ K)

abbrev patch := Proj.basicOpen G f.val

def ratio : Away G f.val := Away.isLocalizationElem f.property g.property

def ratioSection : Γ(Proj G,patch f) := Proj.awayToSection G f.val (ratio f g)

theorem ratio_diag : ratio f f = 1 := by
  apply val_injective
  simp only [ratio, Away.isLocalizationElem, Away.val_mk, val_one]
  exact Localization.mk_self (S := Submonoid.powers f.val) ⟨f.val ^ 1, 1, rfl⟩

theorem ratio_cocycle :
    awayMap G g.property rfl (ratio f g) *
      awayMap G f.property (mul_comm f.val g.val) (ratio g h) =
    awayMap G g.property rfl (ratio f h) := by
  apply val_injective
  rw [val_mul]
  simp only [ratio, Away.isLocalizationElem, Away.mk, val_awayMap_mk, Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  rw [Localization.r_iff_exists]
  use 1
  simp
  ring

theorem ratioSection_diag : ratioSection f f = 1 := by
  rw [ratioSection, ratio_diag, map_one]

theorem ratioSection_open :
    (Proj G).basicOpen (ratioSection f g) = patch f ⊓ patch g := by
  let e := Proj.basicOpenIsoSpec G f.val f.property Nat.zero_lt_one
  have he : (patch f).ι = e.hom ≫ Proj.awayι G f.val f.property Nat.zero_lt_one := by
    change (patch f).ι = e.hom ≫ e.inv ≫ (patch f).ι
    simp
  have ha : (patch f).ι ⁻¹ᵁ patch g = (patch f).ι ⁻¹ᵁ (Proj G).basicOpen (ratioSection f g) := by
    rw [← Scheme.Opens.toSpecΓ_preimage_basicOpen, he, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen G f.property Nat.zero_lt_one g.property Nat.zero_lt_one]
    rw [show e.hom = Proj.basicOpenToSpec G f.val from rfl, Proj.basicOpenToSpec,
      Scheme.Hom.comp_preimage]
    rfl
  have ha' := congrArg (fun U => (patch f).ι ''ᵁ U) ha
  dsimp only at ha'
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_eq_right.mpr (Scheme.basicOpen_le _ _)] at ha'
  exact ha'.symm

variable (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K))

def linearChart : ProjectiveChart i := ⟨i ⁻¹ᵁ patch f,1,Nat.zero_lt_one,f,rfl⟩

def localRatio : Γ(X,(linearChart f i).val) := i.app (patch f) (ratioSection f g)

theorem localRatio_diag : localRatio f f i = 1 := by
  rw [localRatio, ratioSection_diag, map_one]

theorem localRatio_open :
    X.basicOpen (localRatio f g i) = (linearChart f i).val ⊓ (linearChart g i).val := by
  rw [localRatio, ← Scheme.preimage_basicOpen, ratioSection_open]
  rfl

theorem localRatio_restrict {V : X.Opens} (hf : V ≤ (linearChart f i).val)
    {t : MvPolynomial σ K} (e : t = f.val * h.val)
    (ht : V ≤ i ⁻¹ᵁ Proj.basicOpen G t) :
    X.presheaf.map (homOfLE hf).op (localRatio f g i) =
      (Proj.awayToSection G t ≫ i.appLE _ V ht) (awayMap G h.property e (ratio f g)) := by
  change X.presheaf.map (homOfLE hf).op (i.app (patch f)
    (Proj.awayToSection G f.val (ratio f g))) =
    (CommRingCat.ofHom (awayMap G h.property e) ≫ Proj.awayToSection G t ≫
      i.appLE _ V ht) (ratio f g)
  rw [← Category.assoc, Proj.awayMap_awayToSection, Category.assoc, Scheme.Hom.map_appLE]
  rfl

theorem localRatio_cocycle {V : X.Opens} (hf : V ≤ (linearChart f i).val)
    (hg : V ≤ (linearChart g i).val) :
    X.presheaf.map (homOfLE hf).op (localRatio f g i) *
      X.presheaf.map (homOfLE hg).op (localRatio g h i) =
      X.presheaf.map (homOfLE hf).op (localRatio f h i) := by
  have ht : V ≤ i ⁻¹ᵁ Proj.basicOpen G (f.val * g.val) := by
    rw [Proj.basicOpen_mul]
    exact le_inf hf hg
  rw [localRatio_restrict f g g i hf rfl ht,
    localRatio_restrict g h f i hg (mul_comm _ _) ht,
    localRatio_restrict f h g i hf rfl ht, ← map_mul, ratio_cocycle]

def projectiveRings : ChartRings (ProjectiveChart i) where
  ring U := .of Γ(X,U.val)
  res h := (X.presheaf.map (homOfLE (show _ ≤ _ from Subtype.coe_le_coe.mpr h)).op).hom
  res_id U := by
    change (X.presheaf.map (𝟙 _)).hom = _
    simp
  res_comp a b := by
    rw [← CommRingCat.hom_comp, ← X.presheaf.map_comp]
    rfl

variable {I : Type} [IsAffineHom i] (u : I → LinearForm σ K)

theorem affine_chart (U : ProjectiveChart i) : IsAffineOpen U.val := by
  obtain ⟨d,hd,f,hf⟩ := U.property
  rw [hf]
  exact (Proj.isAffineOpen_basicOpen G f.val f.property hd).preimage i

def linearEquations : Equations (projectiveRings i) I where
  U j := linearChart (u j) i
  s j k := localRatio (u j) (u k) i
  diag j := localRatio_diag (u j) i
  cocycle j k l _ hj hk := localRatio_cocycle (u j) (u k) (u l) i hj hk
  loc j k V hj := by
    let a := X.presheaf.map (homOfLE (show V.val ≤ (linearChart (u j) i).val from hj)).op
      (localRatio (u j) (u k) i)
    have he : (V ⊓ linearChart (u k) i).val = X.basicOpen a := by
      dsimp only [a]
      rw [Scheme.basicOpen_res, localRatio_open, ← inf_assoc,
        inf_eq_left.mpr (show V.val ≤ (linearChart (u j) i).val from hj)]
      rfl
    exact (affine_chart i V).isLocalization_of_eq_basicOpen a
      (homOfLE (show (V ⊓ linearChart (u k) i).val ≤ V.val from inf_le_left)) he

end
end ConjectureE.ProjectiveSpace
