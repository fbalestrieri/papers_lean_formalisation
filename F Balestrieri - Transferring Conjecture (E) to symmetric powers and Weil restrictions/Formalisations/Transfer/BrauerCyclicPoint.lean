import Transfer.BrauerTraceEvaluation

/-! # The Galois action on a lifted point of a cyclic torsor -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Transfer.CyclicDetection
open SheafLift SheafLift.Cyclic Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {B : Type} [Field B] {X : Scheme.{0}} {T : X.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)} {i : T ⟶ Brauer.topTest X}

/-- Local transitivity on étale tests implies transitivity over a field. -/
theorem transitive_at_point (t : Torsor i r) (x y : space B ⟶ T.left)
    (h : x ≫ T.hom = y ≫ T.hom) : ∃ g, x ≫ (r g).left = y := by
  haveI : Etale T.hom := T.prop
  let a := pullback.fst T.hom T.hom
  let b := pullback.snd T.hom T.hom
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (a ≫ T.hom) (by infer_instance)
  let u : V ⟶ T := MorphismProperty.Over.homMk a rfl
  let v : V ⟶ T := MorphismProperty.Over.homMk b pullback.condition.symm
  let z := pullback.lift x y h
  obtain ⟨W,j,w,hw,g,he⟩ := t.trans u v ((Brauer.terminalTest _).hom_ext _ _)
    (z (IsLocalRing.closedPoint B))
  refine ⟨g,?_⟩
  let c := pullback.lift (a ≫ (r g).left) b
    (by rw [Category.assoc,MorphismProperty.Over.w]; exact pullback.condition)
  let d := pullback.diagonal T.hom
  have hj : j.left ≫ c = (j.left ≫ b) ≫ d := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc,c,d,pullback.lift_fst,pullback.lift_snd,
        pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id]
    exact congrArg (fun l => l.left) he
  have hs : Set.range (z ≫ c) ⊆ Set.range d := by
    rintro _ ⟨s,rfl⟩
    rw [Subsingleton.elim s (IsLocalRing.closedPoint B),Scheme.Hom.comp_apply,← hw]
    exact ⟨(j.left ≫ b) w,congrArg (fun f => f w) hj.symm⟩
  have H := IsOpenImmersion.lift_fac d (z ≫ c) hs
  have h₁ := congrArg (· ≫ a) H
  have h₂ := congrArg (· ≫ b) H
  simp only [Category.assoc,a,b,c,d,z,pullback.lift_fst,pullback.lift_snd,
    pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id,
    pullback.lift_fst_assoc] at h₁ h₂
  exact h₁.symm.trans h₂

/-- The character of a fibre with a point over a Galois splitting field. -/
theorem point_character {F : Type} [Field F] [Algebra F B] (t : Torsor i r)
    (x : space F ⟶ X) (j : space B ⟶ T.left)
    (hj : j ≫ T.hom = spec (algebraMap F B) ≫ x) :
    ∃ χ : Gal(B/F) →* G, ∀ g, j ≫ (r (χ g)).left = spec g.toAlgHom.toRingHom ≫ j := by
  let s := fun g : Gal(B/F) => spec g.toAlgHom.toRingHom
  have he (g : Gal(B/F)) : j ≫ T.hom = (s g ≫ j) ≫ T.hom := by
    rw [Category.assoc,hj,← Category.assoc]
    unfold s
    rw [spec_comp]
    exact congrArg (fun f : F →+* B => spec f ≫ x) g.toAlgHom.comp_algebraMap.symm
  choose χ hχ using fun g => transitive_at_point t j (s g ≫ j) (he g)
  refine ⟨⟨⟨χ,?_⟩,?_⟩,hχ⟩
  · apply t.free_scheme j
    change j ≫ (r (χ 1)).left = j ≫ (r 1).left
    rw [hχ,t.id]
    change Spec.map (𝟙 _) ≫ j = j ≫ 𝟙 _
    rw [Spec.map_id,Category.id_comp,Category.comp_id]
  · intro g h
    apply t.free_scheme j
    change j ≫ (r (χ (g*h))).left = j ≫ (r (χ g * χ h)).left
    rw [hχ,t.mul]
    change s (g*h) ≫ j = j ≫ (r (χ g)).left ≫ (r (χ h)).left
    rw [← Category.assoc,hχ,Category.assoc,hχ,← Category.assoc]
    unfold s
    rw [spec_comp]
    rfl

end
end ConjectureE.Transfer.CyclicDetection
