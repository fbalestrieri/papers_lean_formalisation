import ConjectureE.GeometricCohomology.IndependentEquations

/-! # Changing generators in an equal-degree linear system -/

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

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {g : MvPolynomial (Fin (n+1)) k}
local notation "Rng" => MvPolynomial (Fin r) k

variable {i : D ⟶ X}

/-- Replace the first equation by itself plus a combination of the
other equations, possibly after change of coefficients. -/
def combine (g : Poly k) (F : Fin r → Poly k) (c : k →+* R) (t : Fin r → R) : Poly R :=
  MvPolynomial.map c g + ∑ l, C (t l) * MvPolynomial.map c (F l)

theorem combine_homogeneous (hg : g.IsHomogeneous d)
    (hF : ∀ a, (F a).IsHomogeneous d) (c : k →+* R) (t : Fin r → R) :
    (combine g F c t).IsHomogeneous d := by
  refine (hg.map c).add (IsHomogeneous.sum _ _ _ fun a _ => ?_)
  simpa only [zero_add] using
    (isHomogeneous_C _ (t a)).mul ((hF a).map c)

theorem combine_eval (g : Poly k) (F : Fin r → Poly k) (c : k →+* R) (t : Fin r → R)
    (b : R →+* A) (v : Fin (n+1) → A) :
    eval₂Hom b v (combine g F c t) =
      eval₂Hom (b.comp c) v g + ∑ a, b (t a) * eval₂Hom (b.comp c) v (F a) := by
  simp only [combine,map_add,map_sum,map_mul,eval₂Hom_C,Hypersurface.eval_map]

theorem combine_zero (g : Poly k) (F : Fin r → Poly k) (c : k →+* R) (t : Fin r → R)
    (b : R →+* A) (v : Fin (n+1) → A) :
    (∀ a, eval₂Hom b v ((Fin.cons (combine g F c t) (fun l => MvPolynomial.map c (F l)) : Fin (r+1) → Poly R) a) = 0)
      ↔ (∀ a, eval₂Hom (b.comp c) v ((Fin.cons g F : Fin (r+1) → Poly k) a) = 0) := by
  simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Hypersurface.eval_map]
  apply and_congr_left
  intro hF
  simp only [combine_eval,hF,mul_zero,Finset.sum_const_zero,add_zero]

abbrev movingForm (g : Poly k) (F : Fin r → Poly k) : Poly Rng :=
  combine g F C MvPolynomial.X

abbrev memberForm (g : Poly k) (F : Fin r → Poly k) (t : Fin r → k) : Poly k :=
  combine g F (RingHom.id _) t

theorem moving_special (g : Poly k) (F : Fin r → Poly k) (t : Fin r → k) :
    MvPolynomial.map (MvPolynomial.eval t) (movingForm g F) = memberForm g F t := by
  have H : (MvPolynomial.eval t).comp C = RingHom.id _ := RingHom.ext fun _ => eval_C _
  simp only [movingForm,memberForm,combine,map_add,map_sum,map_mul,map_C,eval_X,map_map,H]

theorem moving_evaluate (g : Poly k) (F : Fin r → Poly k)
    (b : k →+* A) (v : Fin (n+1) → A) :
    eval₂Hom (MvPolynomial.map b) (C ∘ v) (movingForm g F) =
      affineForm (eval₂Hom b v g) (fun a => eval₂Hom b v (F a)) := by
  have H (f : Poly k) :
      eval₂Hom (MvPolynomial.map (σ := Fin r) b) (C ∘ v) (MvPolynomial.map C f) =
        C (eval₂Hom b v f) := by
    have e : (MvPolynomial.map (σ := Fin r) b).comp C = C.comp b := Monic.Parameters.map_comp_C _ _
    rw [Hypersurface.eval_map,Hypersurface.eval_comp,e]
  simp only [movingForm,combine,map_add,map_sum,map_mul,H,eval₂Hom_C,map_X,affineForm]

theorem ZeroScheme.combine_member (hi : ZeroScheme i j p (Fin.cons g F)) (t : Fin r → k) :
    ZeroScheme i j p (Fin.cons (memberForm g F t) F) := by
  intro B _ x b c v l h hb hc
  rw [hi B _ b c v l h hb hc]
  simpa only [MvPolynomial.map_id,RingHom.comp_id,memberForm] using
    (combine_zero g F (RingHom.id k) t b v).symm

end
end ConjectureE.GeometricCohomology
