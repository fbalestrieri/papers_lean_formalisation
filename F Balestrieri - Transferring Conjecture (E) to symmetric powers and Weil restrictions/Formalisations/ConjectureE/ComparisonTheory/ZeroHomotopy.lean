import ConjectureE.ComparisonTheory.TestArrow

/-! # Comparing degree-zero lifts along composite changes of base -/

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

/-- The first step of a homotopy. The difference of two natural lifts
on the degree-zero term factors naturally through the differential. -/
theorem homotopy_zero {A : Ab X} {B : Ab Y} (i : Y ⟶ X)
    (F H : ∀ U, ChainMap A U B (changed i U))
    (hf : ∀ {U U₁ : X.Etale} (a : U ⟶ U₁), (F U).Square (F U₁) a (changeMap i a))
    (hh : ∀ {U U₁ : X.Etale} (a : U ⟶ U₁), (H U).Square (H U₁) a (changeMap i a))
    (he : ∀ U x, (F U).coeff x = (H U).coeff x) :
    ∃ b : one A ⟶ (etaleDirectImage i).obj (mid B), ∀ U x,
      (F U).zero x - (H U).zero x = atTest b U (atTest (step A) U x) := by
  let f := toDirect (A := mid A) (B := mid B) i (fun U => (F U).zero - (H U).zero)
    (fun a z => by rw [AddMonoidHom.sub_apply,(hf a).zero,(hh a).zero,
      AddMonoidHom.sub_apply,map_sub])
  have e : Injective.ι A ≫ f = 0 := by
    apply hom_ext
    intro U u
    change (F U).zero (atTest (Injective.ι A) _ u) - (H U).zero (atTest (Injective.ι A) _ u) = 0
    rw [(F U).inc,(H U).inc,he,sub_self]
  haveI : Injective ((etaleDirectImage i).obj (mid B)) :=
    (etaleAdj i).map_injective _ inferInstance
  let t := Injective.factorThru (cokernel.desc (Injective.ι A) f e) (Injective.ι (nextObj A))
  have ht : step A ≫ t = f := by
    rw [step,Category.assoc,Injective.comp_factorThru,cokernel.π_desc]
  exact ⟨t,fun U x => congrArg (fun m => atTest m U x) ht.symm⟩

theorem composite_homotopy (i : Y ⟶ X) (j : T ⟶ Y) (n : ℕ) :
    ∃ b : one (μ X n) ⟶ (etaleDirectImage (j ≫ i)).obj (mid (μ T n)), ∀ U x,
      (inTwoSteps n i j U).zero x - (usual n (j ≫ i) U).zero x =
        atTest b U (atTest (step (μ X n)) U x) := by
  refine homotopy_zero (j ≫ i) _ _ (fun a =>
    (usual_square n i a).comp (rootsSquare n j _ _ _ _ _ _ (between_nat i j a)))
    (fun a => usual_square n (j ≫ i) a) ?_
  intro V z
  have he : (between i j V ≫ projTest i V) ≫ V.hom = (changed (j ≫ i) V).hom ≫ j ≫ i :=
    by rw [between_proj,projTest_w]
  have h := root_comp n i j _ (projTest_w i V) _ (between_w i j V) he z
  simpa only [between_proj] using h

namespace Link

abbrev toBase (a : Link i D U) := toChanged i a.map a.eq

theorem natural_zero (a : Link i D U) (x : Sec (mid (μ X n)) U) :
    (a.on n).zero x = res _ a.toBase ((usual n i U).zero x) := by
  have H := (a.square (canonical i U) (s := 𝟙 U) (t := a.toBase)
    ((Category.comp_id a.map).trans (toChanged_fst i _ a.eq).symm)
    n).zero x
  rwa [res_id] at H

theorem natural_composite (a : Link i D U) (b : Link j E D) (x : Sec (mid (μ X n)) U) :
    (b.on n).zero ((a.on n).zero x) =
      res _ (chain a b rfl).toBase ((inTwoSteps n i j U).zero x) := by
  rw [a.natural_zero]
  exact (rootsSquare n j _ b.eq _ (between_w i j U) _ _
    (factor_two i j _ a.eq _ b.eq (chain a b rfl).eq)).zero _

theorem Rel.natural {a : Link i D U} {b : Link i D₁ U₁} {s : U ⟶ U₁} {t : D ⟶ D₁}
    (h : Rel a b s t) : a.toBase ≫ changeMap i s = t ≫ b.toBase :=
  toChanged_natural i _ a.eq _ b.eq s t h

end Link

end
end ConjectureE.SheafLift.Spread
