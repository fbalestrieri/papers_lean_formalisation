import ConjectureE.GeometricCohomology.RatioForms

/-! # Affine tests for the incidence family of ratios -/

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
local notation "G" => projGrading k n
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {g : MvPolynomial (Fin (n+1)) k}
local notation "Rng" => MvPolynomial (Fin r) k

abbrev Ratios (u : Z ⟶ family (Fin r) p) (j : X ⟶ Proj G)
    (g : Poly k) (F : Fin r → Poly k) :=
  ZeroScheme u (first _ p ≫ j) (second _ p) (ratioTuple g F)

theorem ambient_over (u : Z ⟶ family (Fin r) p) :
    ambient u ≫ p = projection u ≫ ground (Fin r) k := by
  rw [ambient,projection,Category.assoc,Category.assoc,pullback.condition]

theorem scalar_over (b : Rng →+* A) : sp b ≫ ground (Fin r) k = sp (b.comp C) := by
  rw [ground,algebraMap_eq]
  exact sp_comp ..

theorem Ratios.test (H : Ratios u j g F) (x : Spec (.of A) ⟶ family (Fin r) p)
    {b : Rng →+* A} {c : k →+* A} {v : Fin (n+1) → A} {l : Fin (n+1)} {h : v l = 1}
    (hx : x ≫ second (Fin r) p = sp b)
    (hc : x ≫ first (Fin r) p ≫ j = affinePoint c v l h) :
    Factors u x ↔ ∀ i, eval₂Hom (b.comp C) v (F i) =
      b (MvPolynomial.X i) * eval₂Hom (b.comp C) v g := by
  rw [H A x b c v l h hx hc]
  simp only [ratioTuple,ratio_eval,sub_eq_zero]

theorem Ratios.on_member (H : Ratios u j g F) (x : Spec (.of A) ⟶ Z)
    {b : Rng →+* A} {c : k →+* A} {v : Fin (n+1) → A} {l : Fin (n+1)} {h : v l = 1}
    (hx : x ≫ projection u = sp b)
    (hc : x ≫ ambient u ≫ j = affinePoint c v l h) :
    ∀ i, eval₂Hom (b.comp C) v (F i) =
      b (MvPolynomial.X i) * eval₂Hom (b.comp C) v g := by
  apply (H.test (x ≫ u) (b := b) (c := c) (v := v) (h := h)
    (by rw [Category.assoc]; exact hx) (by rwa [Category.assoc,← Category.assoc u])).mp
  exact ⟨x,rfl⟩

/-- Over any affine test with invertible denominator, the family is a
graph, with scheme-theoretic uniqueness even for non-reduced rings. -/
theorem Ratios.unique [Mono u] (H : Ratios u j g F)
    {x y : Spec (.of A) ⟶ Z} (he : x ≫ ambient u = y ≫ ambient u)
    {c : k →+* A} {v : Fin (n+1) → A} {l : Fin (n+1)} {h : v l = 1}
    (hc : x ≫ ambient u ≫ j = affinePoint c v l h)
    (hx : x ≫ ambient u ≫ p = sp c) (hg : IsUnit (eval₂Hom c v g)) :
    x = y := by
  obtain ⟨b,hb⟩ := sp_surjective (x ≫ projection u)
  obtain ⟨b',hb'⟩ := sp_surjective (y ≫ projection u)
  have he₁ : b.comp C = c := by
    apply sp_inj
    rw [← scalar_over,hb,Category.assoc,← ambient_over,hx]
  have he₂ : b'.comp C = c := by
    apply sp_inj
    rw [← scalar_over,hb',Category.assoc,← ambient_over,← Category.assoc,← he,Category.assoc,hx]
  have h₁ := H.on_member x hb.symm hc
  have h₂ := H.on_member y hb'.symm (by rw [← Category.assoc,← he,Category.assoc]; exact hc)
  rw [he₁] at h₁
  rw [he₂] at h₂
  have hbb : b = b' := by
    apply MvPolynomial.ringHom_ext
    · exact fun z => DFunLike.congr_fun (he₁.trans he₂.symm) z
    · intro i
      exact hg.mul_left_inj.mp ((h₁ i).symm.trans (h₂ i))
  rw [← cancel_mono u]
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]
    exact he
  · rw [Category.assoc,Category.assoc]
    exact hb.symm.trans ((congrArg sp hbb).trans hb')

theorem Ratios.lift (H : Ratios u j g F) (x : Spec (.of A) ⟶ X)
    {c : k →+* A} {v : Fin (n+1) → A} {l : Fin (n+1)} {h : v l = 1}
    (hc : x ≫ j = affinePoint c v l h)
    (hx : x ≫ p = sp c) (hg : IsUnit (eval₂Hom c v g)) :
    ∃ a : Spec (.of A) ⟶ Z, a ≫ ambient u = x := by
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hg
  let b := eval₂Hom c (fun i => eval₂Hom c v (F i) * w)
  have hb : b.comp C = c := RingHom.ext fun z => eval₂Hom_C _ _ _
  let y := pullback.lift (f := p) (g := ground (Fin r) k) x (sp b)
    (by rw [scalar_over,hb,hx])
  have hy : y ≫ first (Fin r) p = x := pullback.lift_fst ..
  have H' := H.test y (b := b) (c := c) (v := v) (h := h) (pullback.lift_snd ..)
    (by rw [← Category.assoc,hy,hc])
  obtain ⟨a,ha⟩ := H'.mpr (by
    intro i
    rw [hb]
    change _ = eval₂Hom _ _ _ * _
    rw [eval₂Hom_X',mul_assoc,mul_comm w,hw,mul_one])
  exact ⟨a,by rw [ambient,← Category.assoc,ha,hy]⟩

end
end ConjectureE.GeometricCohomology
