import ConjectureE.Hypersurface.TangentBasis

/-! # Smooth fibres of codimension one have nonzero relative differential -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped KaehlerDifferential TensorProduct
namespace ConjectureE.Hypersurface
open SmoothDimension KaehlerDifferential TensorProduct TrivSqZeroExt
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 510000
set_option maxRecDepth 3500

variable {R A B E : Type} [CommRing R] [CommRing A] [CommRing B] [Field E] {m n : ℕ}

variable {X Y S T : Scheme.{0}} {K : Type} [Field K]

theorem jet_range (w : Spec (.of (Dual E)) ⟶ Y) {y : Spec (.of E) ⟶ Y}
    (hw : sp (red E) ≫ w = y) :
    Set.range w ⊆ Set.range y := by
  rintro _ ⟨z,rfl⟩
  let t := IsLocalRing.closedPoint E
  use t
  rw [← hw,Scheme.Hom.comp_apply,Subsingleton.elim (sp (red E) t) z]

theorem bound_arcs (p : Y ⟶ Spec (.of R)) [SmoothOfRelativeDimension m p]
    (u : Y ⟶ Spec (.of A)) (x : Spec (.of E) ⟶ Y) (r : R →+* E)
    (hx : x ≫ p = sp r) (t : Fin n → A)
    (w : Fin n → (Spec (.of (Dual E)) ⟶ Y)) (j : Fin n → A →+* Dual E)
    (hw : ∀ i, sp (red E) ≫ w i = x)
    (hp : ∀ i, w i ≫ p = sp ((constJet E).comp r))
    (hu : ∀ i, w i ≫ u = sp (j i))
    (h : ∀ i l, (j i (t l)).snd = if i = l then 1 else 0) : n ≤ m := by
  obtain ⟨B,b,c,hb,hx',he,hc⟩ := standard_chart (n := m) p (x (IsLocalRing.closedPoint E))
  change b ≫ p = sp c at he
  have hr : Set.range x ⊆ Set.range b := by
    rintro _ ⟨s,rfl⟩
    rwa [Subsingleton.elim s (IsLocalRing.closedPoint E)]
  obtain ⟨e,he'⟩ := Infinitesimal.factor_spec b x hr
  choose v hv using fun i => Infinitesimal.factor_spec b (w i) ((jet_range _ (hw i)).trans hr)
  obtain ⟨a,ha⟩ := sp_surjective (b ≫ u)
  have hec : e.comp c = r := by
    apply sp_inj
    rw [← sp_comp,← he,← Category.assoc,he',hx]
  refine bounded_lifts hc e (a ∘ t) v ?_ ?_ ?_
  · intro i
    apply sp_inj
    rw [← cancel_mono b,← sp_comp,Category.assoc,hv,he',hw]
  · intro i
    apply sp_inj
    rw [← sp_comp,← he,← Category.assoc,hv,hp,hec]
  · intro i l
    have H : (v i).comp a = j i := by
      apply sp_inj
      rw [← sp_comp,ha,← Category.assoc,hv,hu]
    change ((v i).comp a (t l)).snd = _
    rw [H,h]

section Fibre
variable {p : X ⟶ Spec (.of R)} {u : Y ⟶ X} [Mono u]
    {q : S ⟶ Spec (.of K)} {w : S ⟶ Y} {b : Spec (.of K) ⟶ Spec (.of R)}
    (sq : IsPullback w q (u ≫ p) b)
    {i : Spec (.of A) ⟶ X} {f : A} (h : Equation u i f)
    {x : Spec (.of E) ⟶ S} {e : A →+* E} (he : sp e ≫ i = x ≫ w ≫ u)
    {c : R →+* A} (hc : i ≫ p = sp c)

include sq h he hc in
theorem arc_lift (j : A →+* Dual E) (hj : (red E).comp j = e)
    (hjc : j.comp c = (constJet E).comp (e.comp c)) (hz : j f = 0) :
    ∃ a : Spec (.of (Dual E)) ⟶ S, sp (red E) ≫ a = x ∧
      a ≫ q = sp (constJet E) ≫ x ≫ q ∧ a ≫ w ≫ u = sp j ≫ i := by
  obtain ⟨z,hz'⟩ := (h _ j).mpr hz
  have H : z ≫ u ≫ p = (sp (constJet E) ≫ x ≫ q) ≫ b := by
    rw [← Category.assoc,hz',Category.assoc,hc,sp_comp,hjc,← sp_comp,← sp_comp,← hc,
      ← Category.assoc (sp e),he]
    simp only [Category.assoc,sq.w]
  refine ⟨sq.lift _ _ H,?_,sq.lift_snd ..,?_⟩
  · apply sq.hom_ext
    · rw [Category.assoc,sq.lift_fst,← cancel_mono u,Category.assoc,hz',
        ← Category.assoc,sp_comp,hj,he,Category.assoc]
    · rw [Category.assoc,sq.lift_snd,← Category.assoc,sp_comp,red_const]
      change Spec.map (𝟙 _) ≫ _ = _
      rw [Spec.map_id,Category.id_comp]
  · rw [← Category.assoc,sq.lift_fst,hz']

include sq h he hc in
theorem fibre_derivative [IsOpenImmersion i] [SmoothOfRelativeDimension m q]
    (hd : c.IsStandardSmoothOfRelativeDimension (m+1)) :
    letI := c.toAlgebra
    ∃ δ : Derivation R A A, e (δ f) ≠ 0 := by
  letI := c.toAlgebra
  haveI := hd.toAlgebra
  haveI := e.domain_nontrivial
  by_contra! no
  obtain ⟨t,δ,hδ⟩ := coordinate_derivations R A (m+1)
  have hz : e f = 0 := (h E e).mp ⟨x ≫ w,by rw [he,Category.assoc]⟩
  let j (l : Fin (m+1)) := jet e (δ l)
  choose a ha hq hu using fun l => arc_lift sq h he hc (j l) (jet_red _ _) (jet_base e (δ l))
    (jet_zero e (δ l) hz (no (δ l)))
  let v := pullback.fst (w ≫ u) i
  let g := pullback.snd (w ≫ u) i
  let x' := pullback.lift x (sp e) he.symm
  let a' (l) := pullback.lift (a l) (sp (j l)) (hu l)
  haveI := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension m)
    (show SmoothOfRelativeDimension m q from inferInstance) v
  obtain ⟨r,hr⟩ := sp_surjective (x ≫ q)
  have le : m+1 ≤ m := by
    refine bound_arcs (m := m) (v ≫ q) g x' r ?_ t a' j ?_ ?_ ?_ ?_
    · rw [← Category.assoc,show x' ≫ v = x from pullback.lift_fst ..,hr]
    · intro l
      apply pullback.hom_ext
      · rw [Category.assoc,pullback.lift_fst,pullback.lift_fst,ha]
      · rw [Category.assoc,pullback.lift_snd,pullback.lift_snd,sp_comp,jet_red]
    · intro l
      rw [← Category.assoc,show a' l ≫ v = a l from pullback.lift_fst ..,
        hq,← hr,sp_comp]
    · intro l
      exact pullback.lift_snd ..
    · intro l r
      change e (δ l (t r)) = _
      rw [hδ,apply_ite e,map_zero,map_one]
  exact Nat.not_succ_le_self m le

end Fibre

end
end ConjectureE.Hypersurface
