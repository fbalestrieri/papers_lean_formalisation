import ConjectureE.BrauerGeometry.MinorsTransfer
import ConjectureE.CurveMap.NormalizationComparison

/-! # Comparison on the dense open of a finite family -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.BrauerGeometry.Minors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

variable {R A S B : CommRingCat.{0}} {X Y Z : Scheme.{0}} {m : ℕ}

theorem lift_dense {U : X.Opens} (hU : IsAffineOpen U) (t : Spec R ⟶ X)
    [IsSchemeTheoreticallyDominant t] [QuasiCompact t]
    (ht : Set.range t ⊆ U) :
    ∃ a : Γ(X,U) ⟶ R, Spec.map a ≫ hU.fromSpec = t ∧ Function.Injective a.hom := by
  let e := IsOpenImmersion.lift hU.fromSpec t (by rw [hU.range_fromSpec]; exact ht)
  let a := Spec.preimage e
  have E : Spec.map a ≫ hU.fromSpec = t := by
    rw [show Spec.map a = e from Spec.map_preimage e]
    exact IsOpenImmersion.lift_fac ..
  refine ⟨a,E,?_⟩
  have h := t.app_injective U
  rw [← E, Scheme.Hom.comp_app,hU.fromSpec_app_self, Category.assoc,
    (Spec.map a).naturality, ← Category.assoc] at h
  have he : (Scheme.ΓSpecIso Γ(X,U)).inv ≫ (Spec.map a).appTop =
      a ≫ (Scheme.ΓSpecIso R).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso R).hom, Category.assoc,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  intro x y heq
  apply h
  rw [he]
  simp only [ConcreteCategory.comp_apply]
  rw [show a x = a y from heq]

theorem subopen_isPushout {p : Y ⟶ X} [IsFinite p] {U U' : X.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U' ≤ U) :
    IsPushout (p.app U) (X.presheaf.map (homOfLE h).op)
      (Y.presheaf.map (homOfLE (p.preimage_mono h)).op) (p.app U') := by
  apply EtaleLine.pushout_of_spec
  apply IsPullback.of_right _ _ (SpreadCover.open_chart p U hU).flip
  · rw [IsAffineOpen.map_fromSpec,IsAffineOpen.map_fromSpec]
    exact (SpreadCover.open_chart p U' hU').flip
  · rw [← Spec.map_comp,← Spec.map_comp,p.naturality]
    rfl

variable {D W C V : Scheme.{0}} {p : Y ⟶ X} [IsFinite p] {o : W ⟶ X} [IsOpenImmersion o]
    {a : D ⟶ Y} {b : D ⟶ W} {q : C ⟶ V} [IsFinite q] {w : W ⟶ V} [IsOpenImmersion w]
    {d : D ⟶ C} {ρ : V ⟶ X} {g : C ⟶ Y} {U U' : X.Opens} {T : V.Opens}

/-- Compare the two charts over an affine open contained in the common dense open.
Flatness there preserves schematic density after base change to the finite cover. -/
theorem smaller [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral V] [IsLocallyNoetherian V]
    [Nonempty W] [Flat b] [IsSchemeTheoreticallyDominant d]
    (sq : IsPullback a b p o) (sq' : IsPullback d b q w) (hρ : w ≫ ρ = o)
    (h : g ≫ p = q ≫ ρ) (ha : d ≫ g = a)
    (hU : IsAffineOpen U) (hT : IsAffineOpen T) (ht : T ≤ ρ ⁻¹ᵁ U)
    (hU' : IsAffineOpen U') (hn : (U' : Set X).Nonempty) (hu : U' ≤ U)
    (sub : U' ≤ o ''ᵁ (w ⁻¹ᵁ T)) :
    ∃ (j : Γ(V,T) ⟶ Γ(X,U')) (z : Γ(C,q ⁻¹ᵁ T) ⟶ Γ(Y,p ⁻¹ᵁ U')),
      Function.Injective j.hom ∧ Function.Injective z.hom ∧
      q.app T ≫ z = j ≫ p.app U' ∧ ρ.appLE U T ht ≫ j = X.presheaf.map (homOfLE hu).op ∧
      g.appLE _ _ (pre h ht) ≫ z = Y.presheaf.map (homOfLE (p.preimage_mono hu)).op := by
  haveI := isIntegral_of_isOpenImmersion o
  haveI := LocallyOfFiniteType.isLocallyNoetherian o
  haveI := LocallyOfFiniteType.isLocallyNoetherian q
  haveI : Nonempty (Spec Γ(X,U')) := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,-⟩ := (show x ∈ Set.range hU'.fromSpec by rw [hU'.range_fromSpec]; exact hx)
    exact ⟨y⟩
  have ho : U' ≤ o.opensRange := sub.trans (by
    rintro _ ⟨x,-,rfl⟩
    exact ⟨x,rfl⟩)
  obtain ⟨i,k,hi,hk,H⟩ := restrict_chart p sq U' hU' ho
  haveI : IsOpenImmersion (i ≫ o) := by rw [hi]; infer_instance
  haveI := IsOpenImmersion.of_comp i o
  haveI := CurveMap.open_dominant_map i
  haveI := IsSchemeTheoreticallyDominant.of_isDominant i
  haveI := IsSchemeTheoreticallyDominant.of_isPullback H.flip
  haveI := CurveMap.open_dominant_map w
  haveI := IsSchemeTheoreticallyDominant.of_isDominant w
  have Ht : Set.range (i ≫ w) ⊆ T := by
    rintro _ ⟨x,rfl⟩
    have ux : o (i x) ∈ U' := by
      rw [← Scheme.Hom.comp_apply,hi,← SetLike.mem_coe,← hU'.range_fromSpec]
      exact ⟨x,rfl⟩
    obtain ⟨y,hy,he⟩ := sub ux
    rw [Scheme.Hom.comp_apply,← o.injective he]
    exact hy
  obtain ⟨j,hj,ij⟩ := lift_dense hT (i ≫ w) Ht
  obtain ⟨z,hz,iz⟩ := lift_dense (hT.preimage q) (k ≫ d) (by
    rintro _ ⟨x,rfl⟩
    change q ((k ≫ d) x) ∈ T
    rw [← Scheme.Hom.comp_apply,Category.assoc,sq'.w,← Category.assoc,H.w, Category.assoc]
    exact Ht ⟨_,rfl⟩)
  refine ⟨j,z,ij,iz,?_,?_,?_⟩
  · apply Spec.map_injective
    apply (cancel_mono hT.fromSpec).mp
    rw [Spec.map_comp,Spec.map_comp, Category.assoc, Category.assoc, hj,
      (SpreadCover.open_chart q T hT).w,← Category.assoc,hz,Category.assoc,sq'.w,
      ← Category.assoc,H.w,Category.assoc]
  · apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    rw [Spec.map_comp,Category.assoc,IsAffineOpen.SpecMap_appLE_fromSpec _ _ hT,
      ← Category.assoc,hj,Category.assoc,hρ,hi,hU.map_fromSpec hU']
  · apply Spec.map_injective
    apply (cancel_mono (hU.preimage p).fromSpec).mp
    rw [Spec.map_comp,Category.assoc,IsAffineOpen.SpecMap_appLE_fromSpec _ _ (hT.preimage q),
      ← Category.assoc,hz,Category.assoc,ha,hk,(hU.preimage p).map_fromSpec (hU'.preimage p)]

end
end ConjectureE.BrauerGeometry.Minors
