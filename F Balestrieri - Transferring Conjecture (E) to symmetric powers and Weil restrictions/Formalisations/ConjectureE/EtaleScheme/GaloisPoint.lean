import ConjectureE.EtaleScheme.InvariantPoint

/-! # Galois specialization of a finite étale torsor -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.EtaleScheme
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {U : Scheme.{0}} {A : Type} [CommRing A]

variable {G E : Type} [Group G] [Field E] [NumberField E]

theorem descends_point (H : Subgroup Gal(E/ℚ)) (x : Spec (.of E) ⟶ U)
    (hx : ∀ σ ∈ H, spec σ.toAlgHom.toRingHom ≫ x = x) :
    ∃ y : Spec (.of (IntermediateField.fixedField H)) ⟶ U,
      spec (algebraMap (IntermediateField.fixedField H) E) ≫ y = x := by
  let k := IntermediateField.fixedField H
  let w := IsLocalRing.closedPoint E
  obtain ⟨A,j,hj,mem,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x w ∈ (⊤ : U.Opens) from trivial)
  have sub : Set.range x ⊆ Set.range j := by
    rintro _ ⟨a,rfl⟩
    rwa [Subsingleton.elim a w]
  let f := (Spec.preimage (IsOpenImmersion.lift j x sub)).hom
  have he : spec f ≫ j = x := by
    change Spec.map (Spec.preimage _) ≫ _ = _
    rw [Spec.map_preimage,IsOpenImmersion.lift_fac]
  have h (a : A) : f a ∈ k := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have e : spec (σ.toAlgHom.toRingHom.comp f) = spec f := by
      rw [← spec_comp]
      apply (cancel_mono j).mp
      rw [Category.assoc,he,hx σ hσ]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective e)) a
  let z : A →+* k :=
    { toFun := fun a => ⟨f a,h a⟩
      map_zero' := Subtype.ext (map_zero f)
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b => Subtype.ext (map_mul f a b)
      map_add' := fun a b => Subtype.ext (map_add f a b) }
  refine ⟨spec z ≫ j,?_⟩
  rw [← Category.assoc,spec_comp]
  exact he

theorem action_at_point {D : Scheme.{0}} (x : Spec (.of E) ⟶ D) [Mono x]
    (r : G → (D ⟶ D)) (r₁ : r 1 = 𝟙 _) (rm : ∀ g h, r (g*h) = r g ≫ r h)
    (fr : Function.Injective (fun g => x ≫ r g))
    (h : ∀ g, ∃ σ : Gal(E/ℚ), spec σ.toAlgHom.toRingHom ≫ x = x ≫ r g) :
    ∃ ρ : G →* Gal(E/ℚ), Function.Injective ρ ∧
      ∀ g, spec (ρ g).toAlgHom.toRingHom ≫ x = x ≫ r g := by
  choose σ hs using h
  have ext (a b : Gal(E/ℚ))
      (he : spec a.toAlgHom.toRingHom ≫ x = spec b.toAlgHom.toRingHom ≫ x) : a = b :=
    AlgEquiv.ext fun t => DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono x).mp he))) t
  let ρ : G →* Gal(E/ℚ) :=
    { toFun := σ
      map_one' := ext _ _ (by
        rw [hs,r₁,Category.comp_id]
        change x = Spec.map (𝟙 _) ≫ x
        rw [Spec.map_id,Category.id_comp])
      map_mul' := fun a b => ext _ _ (by
        change _ = spec ((σ a).toAlgHom.toRingHom.comp (σ b).toAlgHom.toRingHom) ≫ x
        rw [← spec_comp,Category.assoc,hs,hs,← Category.assoc,hs,Category.assoc,← rm]) }
  refine ⟨ρ,fun a b hab => fr ?_,hs⟩
  change σ a = σ b at hab
  change x ≫ r a = x ≫ r b
  rw [← hs,← hs,hab]

theorem galois_point [IsIntegral U] (p : U ⟶ Spec (.of ℚ)) [LocallyOfFiniteType p]
    (C : Cover U) [IsIntegral C.X] (r : G → (C.X ⟶ C.X)) (r₁ : r 1 = 𝟙 _)
    (rm : ∀ g h, r (g*h) = r g ≫ r h) (hov : ∀ g, r g ≫ C.p = C.p)
    (fr : ∀ (L : Type) [Field L] [NumberField L] (z : Spec (.of L) ⟶ C.X),
      Function.Injective (fun g => z ≫ r g)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (k : IntermediateField ℚ E)
      (_ : IsGalois k E) (x : Spec (.of E) ⟶ C.X) (y : Spec (.of k) ⟶ U)
      (e : Gal(E/k) ≃* G), x ≫ C.p = spec (algebraMap k E) ≫ y ∧
        ∀ g, x ≫ r (e g) = spec g.toAlgHom.toRingHom ≫ x := by
  obtain ⟨E,hE,nE,x,mx,hx⟩ := invariant_point p C
  obtain ⟨ρ,inj,hρ⟩ := action_at_point x r r₁ rm (fr E x) (fun g => hx _ (hov g))
  let H := ρ.range
  let k := IntermediateField.fixedField H
  haveI : IsGalois k E := IsGalois.of_card_aut_eq_finrank k E
    ((Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv H).toEquiv.symm).trans
      (IntermediateField.finrank_fixedField_eq_card H).symm)
  obtain ⟨y,hy⟩ := descends_point H (x ≫ C.p) (by
    rintro _ ⟨g,rfl⟩
    rw [← Category.assoc,hρ,Category.assoc,hov])
  let e := (MonoidHom.ofInjective inj).trans (IntermediateField.subgroupEquivAlgEquiv H)
  refine ⟨E,hE,nE,k,inferInstance,x,y,e.symm,hy.symm,?_⟩
  intro g
  obtain ⟨a,rfl⟩ := e.surjective g
  rw [e.symm_apply_apply]
  exact (hρ a).symm

end
end ConjectureE.EtaleScheme
