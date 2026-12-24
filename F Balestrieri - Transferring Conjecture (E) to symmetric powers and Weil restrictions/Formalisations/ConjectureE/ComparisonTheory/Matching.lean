import ConjectureE.ComparisonTheory.TriangleChart

/-! # Matching the three faces of a Kummer cocycle on an integral model -/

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

open Link
variable [IsAffine S] [IsIntegral S] [IsDominant η] [Flat p]
    (h : IsPullback i q p η) {a : Link i D U} {b : Link i D₁ U₁}
    {s t : U₁ ⟶ U} {l m r : U₂ ⟶ U₁}
    {f g : D₁ ⟶ D} {l' m' r' : D₂ ⟶ D₁}

include h

theorem retract (U : X.Etale) (n : ℕ) :
    ∃ r : Sec (mid (μ Y n)) (changed i U) →+ Sec (mid (μ X n)) U,
      ∀ x, r (atTest (Injective.ι (μ Y n)) _ (((canonical i U).on n).coeff x)) =
        atTest (Injective.ι (μ X n)) U x := by
  let f : Sec (μ X n) U ⟶ Sec (mid (μ Y n)) (changed i U) :=
    AddCommGrpCat.ofHom ((atTest (Injective.ι (μ Y n)) _).comp ((canonical i U).on n).coeff)
  let g : Sec (μ X n) U ⟶ Sec (mid (μ X n)) U :=
    AddCommGrpCat.ofHom (atTest (Injective.ι (μ X n)) U)
  haveI : Mono f := (AddCommGrpCat.mono_iff_injective _).mpr
    ((atTest_injective (Injective.ι (μ Y n)) _).comp
      ((canonical i U).coeff_injective h (canonical_cart ..) n))
  haveI := injective_underlying (mid (μ X n))
  haveI : Injective (Sec (mid (μ X n)) U) := injective_value (mid (μ X n)).obj U
  exact ⟨(Injective.factorThru g f).hom,
    fun x => ConcreteCategory.congr_hom (Injective.comp_factorThru g f) x⟩

theorem matching (ha : a.Cartesian) (v : Sec (mid (μ Y n)) D) :
    ∃ w : Sec (mid (μ X n)) U, ∀ {U₁ : X.Etale} {D₁ : Y.Etale} {b : Link i D₁ U₁},
      b.Cartesian → ∀ {l m r : U₁ ⟶ U} {l' m' r' : D₁ ⟶ D},
      Rel b a l l' → Rel b a m m' → Rel b a r r' → ∀ x : Sec (μ X n) U₁,
      res _ l' v + res _ m' v - res _ r' v = atTest (Injective.ι (μ Y n)) _ ((b.on n).coeff x) →
      res _ l w + res _ m w - res _ r w = atTest (Injective.ι (μ X n)) _ x := by
  haveI := injective_underlying (mid (μ X n))
  let trial (V : X.Etale) (f : V ⟶ U) : Sec (mid (μ X n)) V :=
    (retract h V n).choose (res _ (exists_rel (canonical i V) ha f).choose v)
  have trial_eq (V : X.Etale) (f : V ⟶ U) (g : changed i V ⟶ D)
      (e : Rel (canonical i V) a f g) : trial V f = (retract h V n).choose (res _ g v) := by
    unfold trial
    rw [((exists_rel (canonical i V) ha f).choose_spec).cast ha e]

  obtain ⟨w,hw⟩ := adjust_three (I := (mid (μ X n)).obj) U trial
  refine ⟨w,fun {U₁ D₁ b} hb {l m r l' m' r'} hl hm hr x e => hw U₁ l m r _ ?_⟩
  intro V u
  obtain ⟨z,hz⟩ := exists_rel (canonical i V) hb u
  change trial V (u ≫ l) + trial V (u ≫ m) - trial V (u ≫ r) =
    res _ u (atTest (Injective.ι (μ X n)) _ x)
  rw [trial_eq _ _ _ (hz.comp hl),trial_eq _ _ _ (hz.comp hm),trial_eq _ _ _ (hz.comp hr)]
  have he := congrArg (res (mid (μ Y n)) z) e
  rw [map_sub,map_add,res_comp,res_comp,res_comp,← natural,← (hz.square n).coeff] at he
  rw [← map_add,← map_sub,he,← natural]
  exact (retract h V n).choose_spec _

end
end ConjectureE.SheafLift.Spread
