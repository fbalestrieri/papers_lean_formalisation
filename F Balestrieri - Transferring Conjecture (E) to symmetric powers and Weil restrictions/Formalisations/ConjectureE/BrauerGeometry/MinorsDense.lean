import ConjectureE.BrauerGeometry.MinorsComparison

/-! # Freeness from one determinant and a common dense open -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.BrauerGeometry.Minors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

variable {R A S B : CommRingCat.{0}} {X Y Z : Scheme.{0}} {m : ℕ}

theorem based_push {p : R ⟶ A} {i : R ⟶ S} {j : A ⟶ B} {q : S ⟶ B}
    (sq : IsPushout p i j q) (h : Based p m) : Based q m := by
  letI := p.hom.toAlgebra
  letI := i.hom.toAlgebra
  letI := j.hom.toAlgebra
  letI := q.hom.toAlgebra
  letI := (p ≫ j).hom.toAlgebra
  haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun r =>
    ConcreteCategory.congr_hom sq.w r
  haveI : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp sq.flip
  obtain ⟨e⟩ := h
  exact ⟨(e.baseChange S).map (Algebra.IsPushout.out (R := R) (R' := A)).equiv⟩

theorem restrict_unit {U L : X.Opens} (r : Γ(X,U)) (h : L ≤ U) (le : L ≤ X.basicOpen r) :
    IsUnit ((X.presheaf.map (homOfLE h).op).hom r) := by
  have eq : X.basicOpen ((X.presheaf.map (homOfLE h).op) r) = L := by
    rw [Scheme.basicOpen_res, inf_eq_left.mpr le]
  apply X.toRingedSpace.isUnit_of_isUnit_germ
  intro x hx
  exact (X.mem_basicOpen' _ ⟨x,hx⟩).mp (eq.ge hx)

variable {D W C V : Scheme.{0}} {p : Y ⟶ X} [IsFinite p] {o : W ⟶ X} [IsOpenImmersion o]
    {a : D ⟶ Y} {b : D ⟶ W} {q : C ⟶ V} [IsFinite q] {w : W ⟶ V} [IsOpenImmersion w]
    {d : D ⟶ C} {ρ : V ⟶ X} {g : C ⟶ Y} {U : X.Opens} {T : V.Opens}

theorem inside [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral V]
    [Nonempty W] [Flat b] (sq : IsPullback a b p o) (rk : ∀ x, b.finrank x = m)
    (w : W ⟶ V) [IsOpenImmersion w] (hne : (T : Set V).Nonempty)
    {r : Γ(X,U)} (hr : r ≠ 0) :
    ∃ L : X.Opens, IsAffineOpen L ∧ (L : Set X).Nonempty ∧ L ≤ o ''ᵁ (w ⁻¹ᵁ T) ∧
      L ≤ X.basicOpen r ∧ Based (p.app L) m := by
  haveI := CurveMap.open_dominant_map w
  obtain ⟨_,hy,⟨y,rfl⟩⟩ := (show Dense (Set.range w) from w.denseRange).inter_open_nonempty _ T.isOpen hne
  let O := o ''ᵁ (w ⁻¹ᵁ T)
  have hn : (O : Set X).Nonempty := ⟨o y,y,hy,rfl⟩
  have hb : (X.basicOpen r : Set X).Nonempty := by
    by_contra! h
    exact hr ((basicOpen_eq_bot_iff r).mp (SetLike.coe_injective h))
  obtain ⟨x,hx,hxO⟩ := (O.isOpen.dense hn).inter_open_nonempty _ (X.basicOpen r).isOpen hb
  obtain ⟨L,hL,hxL,-,bl⟩ := near p sq rk x (by
    obtain ⟨z,-,hz⟩ := hxO
    exact ⟨z,hz⟩)
  obtain ⟨_,⟨M,hM,rfl⟩,hxM,sub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ L ⊓ O ⊓ X.basicOpen r from
      ⟨⟨hxL,hxO⟩,hx⟩) (L ⊓ O ⊓ X.basicOpen r).isOpen
  exact ⟨M,hM,⟨x,hxM⟩,fun _ h => (sub h).1.2, fun _ h => (sub h).2,
    based_push (subopen_isPushout hL hM (fun _ h => (sub h).1.1)) bl⟩

theorem based_on [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral V] [IsLocallyNoetherian V]
    [Nonempty W] [Flat b] [IsSchemeTheoreticallyDominant d]
    (sq : IsPullback a b p o) (rk : ∀ x, b.finrank x = m)
    (sq' : IsPullback d b q w) (hρ : w ≫ ρ = o)
    (h : g ≫ p = q ≫ ρ) [IsClosedImmersion (pullback.lift g q h)] (ha : d ≫ g = a)
    (hU : IsAffineOpen U) (hT : IsAffineOpen T) (ht : T ≤ ρ ⁻¹ᵁ U)
    (hne : (T : Set V).Nonempty)
    (gen : letI := (p.app U).hom.toAlgebra
           ∃ (v : Fin m → Γ(Y,p ⁻¹ᵁ U)) (l : Fin m → Γ(Y,p ⁻¹ᵁ U) →ₗ[Γ(X,U)] Γ(X,U)),
             (pairing v l).det ≠ 0 ∧
             (ideal (p.app U) m).map (ρ.appLE U T ht).hom ≤
               Ideal.span {(ρ.appLE U T ht).hom (pairing v l).det}) :
    Based (q.app T) m := by
  letI := (p.app U).hom.toAlgebra
  obtain ⟨v,l,ne,le⟩ := gen
  obtain ⟨L,hL,hn,sub,hb,bl⟩ := inside sq rk w hne ne
  have hu := hb.trans (X.basicOpen_le _)
  obtain ⟨j,z,hj,hz,he,hij,huz⟩ := smaller sq sq' hρ h ha hU hT ht hL hn hu sub
  apply based_of_chart (p.app U) (q.app T) (p.app L) (ρ.appLE U T ht)
    (g.appLE _ _ (pre h ht)) j z he _ hj hz bl (span_app h ht hU hT)
  · refine ⟨v,l,?_,le⟩
    rw [hij]
    exact restrict_unit _ hu hb
  · rw [hij,huz]
    exact subopen_isPushout hU hL hu

end
end ConjectureE.BrauerGeometry.Minors
