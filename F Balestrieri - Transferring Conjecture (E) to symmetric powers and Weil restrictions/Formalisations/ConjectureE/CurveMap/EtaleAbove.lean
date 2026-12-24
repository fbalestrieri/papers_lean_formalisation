import ConjectureE.CurveMap.NormalizationComparison

/-! # The points above which a finite cover is étale -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ChowFiniteOrder
namespace ConjectureE.CurveMap
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

variable {X Y Z T : Scheme.{0}} {k : Type} [Field k]

/-- A smooth neighbourhood of the base point over which the whole
finite cover is étale. -/
def EtaleAbove (f : X ⟶ Y) (y : Y) : Prop :=
  ∃ (S : Scheme.{0}) (s : S ⟶ Y), Smooth s ∧ QuasiCompact s ∧ y ∈ Set.range s ∧
    ∀ {P : Scheme.{0}} {i : P ⟶ X} {a : P ⟶ S}, IsPullback i a f s → Etale a

theorem etale_above_of_square {f : X ⟶ Y} {g : T ⟶ Y} {i : Z ⟶ X} {b : Z ⟶ T}
    (sq : IsPullback i b f g) [Smooth g] [QuasiCompact g] [Etale b] (t : T) :
    EtaleAbove f (g t) := by
  refine ⟨_,g,inferInstance,inferInstance,⟨t,rfl⟩,?_⟩
  intro P j a h
  let u := h.isoPullback ≪≫ sq.isoPullback.symm
  have he : u.hom ≫ b = a := by
    change (h.isoPullback.hom ≫ sq.isoPullback.inv) ≫ b = _
    rw [Category.assoc,show sq.isoPullback.inv ≫ b = pullback.snd f g from
      (Iso.inv_comp_eq _).mpr sq.isoPullback_hom_snd.symm,h.isoPullback_hom_snd]
  rw [← he]
  infer_instance

theorem etale_above_change {f : X ⟶ Y} {g : T ⟶ Y} {i : Z ⟶ X} {b : Z ⟶ T}
    (sq : IsPullback i b f g) [Smooth g] [QuasiCompact g] (t : T) :
    EtaleAbove b t ↔ EtaleAbove f (g t) := by
  constructor
  · rintro ⟨S,s,_,_,⟨w,rfl⟩,h⟩
    haveI := h (IsPullback.of_hasPullback b s)
    exact etale_above_of_square ((IsPullback.of_hasPullback b s).paste_horiz sq) w
  rintro ⟨S,s,_,_,⟨w,hw⟩,h⟩
  obtain ⟨u,hu,-⟩ := Scheme.Pullback.exists_preimage_pullback t w hw.symm
  refine ⟨_,pullback.fst g s,inferInstance,inferInstance,⟨u,hu⟩,?_⟩
  intro P j a H
  have c := H.paste_horiz sq
  rw [pullback.condition] at c
  let d := IsPullback.of_hasPullback f s
  let e := d.lift (j ≫ i) (a ≫ pullback.snd g s) (by rw [c.w,Category.assoc])
  exact MorphismProperty.of_isPullback (IsPullback.of_right
    (h₁₁ := e) (h₂₁ := pullback.snd g s) (by rw [show e ≫ pullback.fst f s = j ≫ i from d.lift_fst ..]; exact c)
      (IsPullback.lift_snd ..) d) (h d)

theorem etale_above_all (f : X ⟶ Y) (h : ∀ y, EtaleAbove f y) : Etale f := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Etale)
  intro y
  obtain ⟨S,s,_,_,hy,H⟩ := h y
  let U : Y.Opens := ⟨_,s.isOpenMap.isOpen_range⟩
  let v := IsOpenImmersion.lift U.ι s (by rw [Scheme.Opens.range_ι]; exact le_rfl)
  have he : v ≫ U.ι = s := IsOpenImmersion.lift_fac ..
  haveI : Surjective v := by
    constructor
    intro z
    obtain ⟨w,hw⟩ := (show U.ι z ∈ Set.range s from z.property)
    exact ⟨w,U.ι.injective (by rw [← Scheme.Hom.comp_apply,he,hw])⟩
  haveI : QuasiCompact (v ≫ U.ι) := he.symm ▸ ‹QuasiCompact s›
  haveI := QuasiCompact.of_comp v U.ι
  have sq : IsPullback (𝟙 _) v s U.ι :=
    IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans he.symm⟩
  haveI : Flat v := MorphismProperty.of_isPullback sq (inferInstanceAs (Flat s))
  let t := IsPullback.of_hasPullback (f ∣_ U) v
  have q := t.paste_horiz (isPullback_morphismRestrict f U).flip
  rw [he] at q
  exact ⟨U,hy,MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) t.flip
    ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩ (H q)⟩

theorem etale_above_iso {f : X ⟶ Y} {g : Z ⟶ Y} (i : Z ⟶ X) [IsIso i]
    (e : i ≫ f = g) (y : Y) : EtaleAbove g y ↔ EtaleAbove f y := by
  have sq : IsPullback i g f (𝟙 _) := IsPullback.of_horiz_isIso
    ⟨e.trans (Category.comp_id _).symm⟩
  exact etale_above_change sq y

end
end ConjectureE.CurveMap
