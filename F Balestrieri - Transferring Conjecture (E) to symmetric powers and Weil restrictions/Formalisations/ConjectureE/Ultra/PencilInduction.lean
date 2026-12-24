import ConjectureE.Ultra.PencilGenerators
import ConjectureE.Ultra.PencilCurves

/-! # Induction by generic sections over ultraproducts of finite fields -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Pencil
variable {F L : Type} [Field F] [Field L] [Algebra F L]

variable {A : Type} [CommRing A] [Algebra F A] [IsDomain A] [Algebra.FiniteType F A]
    [Algebra A L] [IsScalarTower F A L] [IsFractionRing A L]

omit [IsDomain A] in
theorem cut [CharZero F] (u : UniversalDomain F L)
    {n : ℕ} (s : Finset A) (hs : Algebra.adjoin F (↑s : Set A) = ⊤)
    (hsn : s.card ≤ n+1) {a b : A} (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b)
    (h : Function.Injective (atPair F (algebraMap A L a) (algebraMap A L b)))
    {E : Type} [Field E] [Algebra (Params F) E]
    (sp : Specializes ((algebraMap (Params F) E).comp (algebraMap F (Params F))))
    (d : PointsUpTo E n) : DensePoints F A := by
  classical
  letI : Algebra (Params F) (Line L) := (inclusion h).toAlgebra
  have e : algebraMap (Params F) (Line L) = inclusion h := rfl
  have hu := geometric_section e u
  let f := (coeff L).comp (algebraMap A L)
  have hf : Function.Injective f := (coeff L).injective.comp (IsFractionRing.injective _ _)
  let t := (s.erase a).image f
  have ht : t.card ≤ n := Finset.card_image_le.trans (by
    rw [Finset.card_erase_of_mem ha]
    omega)
  have hc : f.comp (algebraMap F A) = (algebraMap (Params F) (Line L)).comp
      (algebraMap F (Params F)) := by
    apply RingHom.ext
    intro c
    rw [e,RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,inclusion_const]
    change algebraMap L (Line L) (algebraMap A L (algebraMap F A c)) = _
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  apply specialize_adjoin t ht hu d sp f hf hc
  let D := Algebra.adjoin (Params F) (↑t : Set (Line L))
  have hm (c : A) (hne : c ≠ a) (hc : c ∈ s) : f c ∈ D := by
    apply Algebra.subset_adjoin
    exact Finset.mem_image.mpr ⟨c,Finset.mem_erase.mpr ⟨hne,hc⟩,rfl⟩
  intro z
  change f z ∈ D
  have hz : z ∈ Algebra.adjoin F (↑s : Set A) := by rw [hs]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem c hc =>
    by_cases he : c = a
    · subst c
      have hy := D.algebraMap_mem (parameter F (C X))
      have hx := D.algebraMap_mem (parameter F X)
      rw [e,inclusion_slope] at hy
      rw [e,inclusion_intercept] at hx
      change slope L * f b + f a ∈ D at hx
      simpa only [add_sub_cancel_left] using D.sub_mem hx (D.mul_mem hy (hm b ne.symm hb))
    exact hm c he hc
  | algebraMap c =>
    rw [show f (algebraMap F A c) = _ from DFunLike.congr_fun hc c]
    exact D.algebraMap_mem _
  | add x y _ _ hx hy => rw [map_add]; exact D.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact D.mul_mem hx hy

theorem upto (n : ℕ) {ι : Type} (U : Ultrafilter ι) (G : ι → Type)
    [∀ i, Field (G i)] [∀ i, Finite (G i)] [CharZero (Product U G)] :
    PointsUpTo (Product U G) n := by
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    intro B _ _ _ u s hcard hs
    haveI : Algebra.FiniteType (Product U G) B := ⟨⟨s,hs⟩⟩
    have pl : PlanePoints (Product U G) := fun _ _ _ _ _ _ _ b _ hw => Plane.plane_point b hw
    have hu := u.fractions (FractionRing B)
    by_cases h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬Function.Injective
        (atPair (Product U G) (algebraMap B (FractionRing B) a) (algebraMap B (FractionRing B) b))
    · exact no_pair pl hu s hs h
    push Not at h
    obtain ⟨a,ha,b,hb,ne,inj⟩ := h
    obtain ⟨J,V,G',_,_,_,j,hj⟩ := extension U G
    letI := j.toAlgebra
    have hn := Finset.card_pos.mpr ⟨a,ha⟩
    have d := ih (n-1) (by omega) V G'
    exact cut hu s hs (n := n-1) (by omega) ha hb ne inj (E := Product V G') hj d

/-- Rational points meet every nonempty principal open of every geometrically
integral affine variety over a characteristic-zero ultraproduct of finite fields. -/
theorem affine_points {ι : Type} (U : Ultrafilter ι) (G : ι → Type)
    [∀ i, Field (G i)] [∀ i, Finite (G i)] [CharZero (Product U G)]
    (B : Type) [CommRing B] [Algebra (Product U G) B] [Algebra.FiniteType (Product U G) B]
    [IsDomain B] (u : UniversalDomain (Product U G) B) : DensePoints (Product U G) B := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := Product U G) (A := B)
  exact upto s.card U G B u s le_rfl hs

end Pencil
end
end ConjectureE.Ultra
