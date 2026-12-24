import ConjectureE.SheafLift.LocalUnits

/-! # Maps of étale tests over changes of the base scheme -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Spread
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {Ω : Type} [Field Ω] {X Y S T V W : Scheme.{0}}
    {P Q L M : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω} {i : Y ⟶ X}
    {η : space Ω ⟶ S}

local notation "μ" => KummerSequence.rootsOfUnity
variable {U U₁ U₂ U₃ : X.Etale} {D D₁ D₂ D₃ : Y.Etale}
    {E E₁ E₂ E₃ : T.Etale} {j : T ⟶ Y} {n : ℕ}

/-- A map of tests need not be Cartesian. It still induces the
comparison on coefficients and the first three resolution terms. -/
structure Link (i : Y ⟶ X) (D : Y.Etale) (U : X.Etale) where
  map : D.left ⟶ U.left
  eq : map ≫ U.hom = D.hom ≫ i

namespace Link

def canonical (i : Y ⟶ X) (U : X.Etale) : Link i (changed i U) U :=
  ⟨projTest i U,projTest_w i U⟩

def top (i : Y ⟶ X) : Link i (Brauer.topTest Y) (Brauer.topTest X) :=
  ⟨i,(Category.comp_id _).trans (Category.id_comp _).symm⟩

def pre (a : Link i D U) (s : D₁ ⟶ D) : Link i D₁ U :=
  ⟨s.left ≫ a.map,by rw [Category.assoc,a.eq,← Category.assoc,MorphismProperty.Over.w]⟩

def chain (a : Link i D U) (b : Link j E D) {r : T ⟶ X} (e : j ≫ i = r) :
    Link r E U :=
  ⟨b.map ≫ a.map,by rw [Category.assoc,a.eq,← Category.assoc,b.eq,Category.assoc,e]⟩

def Cartesian (a : Link i D U) : Prop := IsPullback a.map D.hom U.hom i

theorem canonical_cart (i : Y ⟶ X) (U : X.Etale) : (canonical i U).Cartesian :=
  IsPullback.of_hasPullback ..

theorem top_cart (i : Y ⟶ X) : (top i).Cartesian :=
  show IsPullback i (𝟙 Y) (𝟙 X) i from IsPullback.of_vert_isIso ⟨(top i).eq⟩

abbrev on (a : Link i D U) (n : ℕ) := rootsMap n i a.map a.eq

theorem square (a : Link i D U) (b : Link i D₁ U₁)
    {s : U ⟶ U₁} {t : D ⟶ D₁} (e : a.map ≫ s.left = t.left ≫ b.map) (n : ℕ) :
    (a.on n).Square (b.on n) s t :=
  rootsSquare n i _ _ _ _ s t e

theorem terminal (a : Link i D U) (n : ℕ) :
    (a.on n).Square (rootsGlobal n i) (toTop U) (toTop D) :=
  square a (top i) a.eq n

theorem chain_coeff (a : Link i D U) (b : Link j E D) {r : T ⟶ X} (e : j ≫ i = r)
    (x : Sec (μ X n) U) : ((chain a b e).on n).coeff x =
      (b.on n).coeff ((a.on n).coeff x) := by
  subst r
  exact (root_comp n i j _ a.eq _ b.eq (chain a b rfl).eq x).symm

theorem in_generic [IsAffine S] [IsIntegral S] [IsDominant η] [Flat p]
    (h : IsPullback i q p η) (a : Link i D U) (ha : a.Cartesian) :
    Function.Injective a.map.appTop.hom := by
  haveI := IsSchemeTheoreticallyDominant.of_isDominant η
  haveI : IsSchemeTheoreticallyDominant a.map :=
    IsSchemeTheoreticallyDominant.of_isPullback ((IsPullback.paste_vert ha h).flip)
  haveI : QuasiCompact a.map := MorphismProperty.of_isPullback
    (P := @QuasiCompact) (IsPullback.paste_vert ha h).flip inferInstance
  exact a.map.app_injective ⊤

theorem coeff_injective [IsAffine S] [IsIntegral S] [IsDominant η] [Flat p]
    (h : IsPullback i q p η) (a : Link i D U) (ha : a.Cartesian) (n : ℕ) :
    Function.Injective (a.on n).coeff := root_injective n i _ _ (a.in_generic h ha)

end Link

end
end ConjectureE.SheafLift.Spread
