import ConjectureE.BrauerGeometry.MinorsOpen

/-! # Affine generation for closed subschemes of a base change -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.BrauerGeometry.Minors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

variable {R A S B : CommRingCat.{0}} {X Y Z : Scheme.{0}} {m : ℕ}

section Squares
variable {C V A' T U B' : Scheme.{0}} {p : Y ⟶ X} {ρ : V ⟶ X} {q : C ⟶ V}
    {g : C ⟶ Y} {p' : A' ⟶ U} {ρ' : T ⟶ U} {q' : B' ⟶ T}
    {g' : B' ⟶ A'} {i : U ⟶ X} {j : A' ⟶ Y} {l : T ⟶ V} {k : B' ⟶ C}

theorem closed_slice (h : g ≫ p = q ≫ ρ)
    [IsClosedImmersion (pullback.lift g q h)] (h' : g' ≫ p' = q' ≫ ρ')
    (a : IsPullback j p' p i) (b : IsPullback k q' q l)
    (hi : ρ' ≫ i = l ≫ ρ) (hj : g' ≫ j = k ≫ g) :
    IsClosedImmersion (pullback.lift g' q' h') := by
  have H := (IsPullback.of_hasPullback p' ρ').paste_horiz a
  rw [hi] at H
  let t := pullback.lift (pullback.fst p' ρ' ≫ j) (pullback.snd p' ρ' ≫ l)
    (show _ ≫ p = _ ≫ ρ by rw [H.w, Category.assoc])
  have ht : IsPullback t (pullback.snd p' ρ') (pullback.snd p ρ) l :=
    IsPullback.of_right (by rw [show t ≫ pullback.fst p ρ = pullback.fst p' ρ' ≫ j from pullback.lift_fst ..]; exact H)
      (pullback.lift_snd ..) (.of_hasPullback p ρ)
  have he : k ≫ pullback.lift g q h = pullback.lift g' q' h' ≫ t := by
    apply pullback.hom_ext <;> simp [t,hj,b.w]
  have hsq : IsPullback k (pullback.lift g' q' h') (pullback.lift g q h) t := by
    apply IsPullback.of_bot _ he ht
    simpa only [pullback.lift_snd] using b
  exact MorphismProperty.of_isPullback hsq inferInstance
end Squares

theorem span_of_pushout {L : CommRingCat.{0}} {p : R ⟶ A} {i : R ⟶ S} {x : A ⟶ L}
    {y : S ⟶ L} (sq : IsPushout p i x y) (f : L ⟶ B) (hf : Function.Surjective f.hom) :
    letI := (y ≫ f).hom.toAlgebra
    Submodule.span S (Set.range (x ≫ f).hom) = ⊤ := by
  letI := (y ≫ f).hom.toAlgebra
  letI := p.hom.toAlgebra
  letI := i.hom.toAlgebra
  letI := x.hom.toAlgebra
  letI := y.hom.toAlgebra
  letI := (p ≫ x).hom.toAlgebra
  haveI : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun r =>
    ConcreteCategory.congr_hom sq.w r
  haveI : Algebra.IsPushout R S A L := CommRingCat.isPushout_iff_isPushout.mp sq.flip
  let N := Submodule.span S (Set.range (x ≫ f).hom)
  refine top_unique ?_
  intro b _
  obtain ⟨z,rfl⟩ := hf b
  refine Algebra.IsPushout.out (R := R) (S := S) (R' := A) (S' := L) |>.inductionOn z
    (fun z => f.hom z ∈ N) ?_ ?_ ?_ ?_
  · change f.hom 0 ∈ N
    rw [map_zero]; exact N.zero_mem
  · exact fun a => Submodule.subset_span ⟨a,rfl⟩
  · intro s l hl
    have e : f.hom (s • l) = s • f.hom l := map_mul f.hom (y.hom s) l
    change f.hom (s • l) ∈ N
    rw [e]; exact N.smul_mem s hl
  · intro l t hl ht
    change f.hom (l + t) ∈ N
    rw [map_add]; exact N.add_mem hl ht

theorem span_of_closed {p : R ⟶ A} {i : R ⟶ S} {u : A ⟶ B} {q : S ⟶ B}
    (h : Spec.map u ≫ Spec.map p = Spec.map q ≫ Spec.map i)
    [IsClosedImmersion (pullback.lift (Spec.map u) (Spec.map q) h)] :
    letI := q.hom.toAlgebra
    Submodule.span S (Set.range u.hom) = ⊤ := by
  have e : p ≫ u = i ≫ q := Spec.map_injective (by simpa only [Spec.map_comp] using h)
  let f := pushout.desc u q e
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _ (IsPushout.of_hasPushout p i)
  have he : Spec.map f = pullback.lift (Spec.map u) (Spec.map q) h ≫ sq.isoPullback.inv := by
    apply sq.hom_ext <;> simp [f,← Spec.map_comp]
  haveI : IsClosedImmersion (Spec.map f) := by rw [he]; infer_instance
  have hf := Disc.spec_surjective (Spec.map f)
  rw [Spec.preimage_map] at hf
  have H := span_of_pushout (IsPushout.of_hasPushout p i) f hf
  dsimp only [f] at H
  rw [pushout.inl_desc, pushout.inr_desc] at H
  exact H

end
end ConjectureE.BrauerGeometry.Minors
