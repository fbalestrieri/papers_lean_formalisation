import ConjectureE.GeometricCohomology.TangentDirections
import ConjectureE.GeometricCohomology.EqualFlags

/-! # Every equation of a smooth complete intersection is transverse -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D : Scheme.{0}} {r : ℕ} {u : D ⟶ X} {q : X ⟶ Spec (.of R)} {a : Spec (.of A) ⟶ X}
    {E : Type} [Field E] {b : R →+* A}

/-- The expected relative dimension and smoothness imply that the
first equation has nonzero relative differential. Tested on all jets,
this argument works over an arbitrary coefficient ring. -/
theorem derivative_of_equations [Mono u] [IsOpenImmersion a]
    [hs : SmoothOfRelativeDimension m (u ≫ q)]
    (hb : a ≫ q = sp b) (hd : b.IsStandardSmoothOfRelativeDimension (m+r+1))
    {x : Spec (.of E) ⟶ D} {e : A →+* E} (he : sp e ≫ a = x ≫ u)
    {f : A} {F : Fin r → A}
    (h : ∀ (B : Type) [CommRing B] (t : A →+* B),
      Factors u (sp t ≫ a) ↔ t f = 0 ∧ ∀ l, t (F l) = 0) :
    letI := b.toAlgebra
    ∃ δ : Derivation R A A, e (δ f) ≠ 0 := by
  letI := b.toAlgebra
  by_contra! hδ
  obtain ⟨hf,hF⟩ := (h E e).mp ⟨x,he.symm⟩
  obtain ⟨t,z,hz,hb',hf',hF',h'⟩ :=
    excess_jets hd e hf hF (m := m+1) (by omega) hδ
  choose v hv using fun l => (h (Dual E) (z l)).mpr ⟨hf' l,hF' l⟩
  let w := pullback.fst u a
  let g := pullback.snd u a
  let x' := pullback.lift x (sp e) he.symm
  let v' (l) := pullback.lift (v l) (sp (z l)) (hv l)
  have hw : w ≫ u ≫ q = g ≫ sp b := by
    rw [← hb]
    exact pullback.condition_assoc q
  haveI := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension m) hs w
  have H : m+1 ≤ m := by
    refine bound_arcs (m := m) (w ≫ u ≫ q) g x' (e.comp b) ?_ t v' z ?_ ?_ ?_ h'
    · rw [hw,← Category.assoc,show x' ≫ g = sp e from pullback.lift_snd ..,sp_comp]
    · intro l
      rw [← cancel_mono g,Category.assoc,pullback.lift_snd,pullback.lift_snd,sp_comp,hz]
    · intro l
      rw [hw,← Category.assoc,show v' l ≫ g = sp (z l) from pullback.lift_snd ..,sp_comp,hb']
    · intro l
      exact pullback.lift_snd ..
  exact Nat.not_succ_le_self m H

variable {f : MvPolynomial (Fin (n+1)) R} {F : Fin r → MvPolynomial (Fin (n+1)) R}

theorem ZeroScheme.affine (H : ZeroScheme u j q F)
    {c : k →+* A} {v : Fin (n+1) → A} {i : Fin (n+1)} {h : v i = 1}
    (hb : a ≫ q = sp b) (hc : a ≫ j = affinePoint c v i h) (t : A →+* B) :
    Factors u (sp t ≫ a) ↔ ∀ l, t (eval₂Hom b v (F l)) = 0 := by
  simp only [Hypersurface.eval_comp]
  apply H B _ _ (t.comp c) _ i (by simp [h])
  · rw [Category.assoc,hb,sp_comp]
  · rw [Category.assoc,hc,sp,affinePoint_natural]

theorem ZeroScheme.transverse [Mono u] [IsOpenImmersion a]
    [SmoothOfRelativeDimension m (u ≫ q)] (H : ZeroScheme u j q (Fin.cons f F))
    {c : k →+* A} {v : Fin (n+1) → A} {i : Fin (n+1)} {h : v i = 1}
    (hb : a ≫ q = sp b) (hc : a ≫ j = affinePoint c v i h)
    (hd : b.IsStandardSmoothOfRelativeDimension (m+r+1))
    {x : Spec (.of E) ⟶ D} {e : A →+* E} (he : sp e ≫ a = x ≫ u) :
    Transverse b (eval₂Hom b v f) (sp e (IsLocalRing.closedPoint E)) := by
  obtain ⟨δ,hδ⟩ := derivative_of_equations hb hd he
    (f := eval₂Hom b v f) (F := fun i => eval₂Hom b v (F i)) (by
      intro B _ t
      rw [H.affine hb hc t]
      exact ⟨fun h => ⟨h 0,fun l => h l.succ⟩,fun h => Fin.cases h.1 h.2⟩)
  exact ⟨δ,mt (closed_preimage e _).mp hδ⟩

/-- Relative Jacobian criterion along a smooth subvariety, applied
to one equation of its defining ideal. Only local smoothness of the
ambient variety along the given point is needed. -/
theorem ZeroScheme.first_dim [Mono u] [SmoothOfRelativeDimension m (u ≫ q)]
    (H : ZeroScheme u j q (Fin.cons f F)) {l : Y ⟶ X} [Mono l]
    (hl : Cut l j q f) {z : D} {y : Y} (hy : l y = u z)
    (h0 : DimAt (m+r+1) q (u z)) : DimAt (m+r) (l ≫ q) y := by
  obtain ⟨V,i,hi,⟨t,ht⟩,hp⟩ := h0
  obtain ⟨A,a,b,c,v,k,h,ha,⟨w,hw⟩,hb,hc,hd⟩ :=
    coordinate_chart (m := m+r+1) (i ≫ j) (i ≫ q) t
  rw [← Category.assoc] at hb hc
  let E := D.residueField z
  let x := D.fromSpecResidueField z
  let s := IsLocalRing.closedPoint E
  have Hx : Set.range (x ≫ u) ⊆ Set.range (a ≫ i) := by
    rintro _ ⟨z',rfl⟩
    exact ⟨w,by rw [Scheme.Hom.comp_apply,hw,ht,Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]⟩
  obtain ⟨e,he⟩ := Infinitesimal.factor_spec _ _ Hx
  have tr := H.transverse (m := m) hb hc hd (e := e) (x := x) he
  have eq := hl A _ b c v k h hb hc
  have hy' : l y = (a ≫ i) (sp e s) := by
    change l y = (Infinitesimal.spec e ≫ a ≫ i) s
    rw [he,Scheme.Hom.comp_apply]
    exact hy.trans (congrArg u (show x s = z from Scheme.fromSpecResidueField_apply ..).symm)
  obtain ⟨B,g,hg,⟨b',hb'⟩,H'⟩ := transverse_local tr (standard_map b hd)
  change sp g b' = sp e s at hb'
  rw [← hb'] at hy'
  obtain ⟨d,sq⟩ := (eq.restrict g).square
  haveI : IsOpenImmersion d :=
    MorphismProperty.of_isPullback sq.flip (inferInstanceAs (IsOpenImmersion (sp g ≫ a ≫ i)))
  obtain ⟨y',hy'',_⟩ := Scheme.exists_preimage_of_isPullback sq y b' hy'
  refine ⟨_,d,inferInstance,⟨y',hy''⟩,?_⟩
  rw [← Category.assoc,sq.w,Category.assoc,Category.assoc,hb,sp_comp]
  exact H'

end
end ConjectureE.GeometricCohomology
