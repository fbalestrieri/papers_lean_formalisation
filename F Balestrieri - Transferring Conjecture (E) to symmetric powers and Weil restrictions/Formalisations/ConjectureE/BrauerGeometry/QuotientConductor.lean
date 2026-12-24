import ConjectureE.BrauerGeometry.QuotientLift

/-! # Extending a ring map after inverting a conductor -/

namespace ConjectureE.BrauerGeometry.Quotient
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3500

open Polynomial
variable {k R A B C T : Type} [Field k] [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [CommRing T]

theorem extend_ring (f : A →+* B) (hf : Function.Injective f) (d : A)
    (hs : ∀ b, ∃ a, f a = f d * b) (g : A →+* C) (hg : IsUnit (g d)) :
    ∃ h : B →+* C, ∀ a, h (f a) = g a := by
  choose t ht using hs
  let u (b : B) : C := ↑hg.unit⁻¹ * g (t b)
  have he (b : B) : g d * u b = g (t b) := by
    dsimp [u]
    rw [← mul_assoc,IsUnit.mul_val_inv,one_mul]
  have hu (x : A) : u (f x) = g x := by
    apply hg.mul_left_cancel
    rw [he,← map_mul,show t (f x) = d*x by apply hf; rw [ht,map_mul]]
  refine ⟨{
    toFun := u
    map_one' := by rw [← map_one f,hu,map_one]
    map_zero' := by rw [← map_zero f,hu,map_zero]
    map_add' := ?_
    map_mul' := ?_ },hu⟩
  · intro x y
    apply hg.mul_left_cancel
    apply hg.mul_left_cancel
    rw [he,show g d * (g d * (u x * u y)) = g d * u x * (g d * u y) by ring,he,he,
      ← map_mul,← map_mul]
    apply congrArg g
    apply hf
    rw [map_mul,map_mul,ht,ht,ht]
    ring
  · intro x y
    apply hg.mul_left_cancel
    rw [he,mul_add,he,he,← map_add]
    apply congrArg g
    apply hf
    rw [ht,map_add,ht,ht,mul_add]

variable [Algebra R B] (P : R[X]) (f : AdjoinRoot P →ₐ[R] B)
    (hi : Function.Injective f) (d : R) (hs : ∀ b, ∃ a, f a = algebraMap R B d * b)

include hi hs in
theorem extend_root (g : R →+* C) (hd : IsUnit (g d)) (x : C) (hx : P.eval₂ g x = 0) :
    ∃ h : B →+* C, ∀ r, h (algebraMap R B r) = g r := by
  let D := AdjoinRoot.of P d
  have he (r : R) : f (AdjoinRoot.of P r) = algebraMap R B r := f.commutes r
  let u := AdjoinRoot.lift g x hx
  obtain ⟨h,hh⟩ := extend_ring f.toRingHom hi D (by
    intro b
    change ∃ a, f a = f (AdjoinRoot.of P d) * b
    rw [he]
    exact hs b) u (by
      change IsUnit (AdjoinRoot.lift g x hx (AdjoinRoot.of P d))
      rwa [AdjoinRoot.lift_of])
  refine ⟨h,fun r => ?_⟩
  rw [← he]
  exact (hh (AdjoinRoot.of P r)).trans (AdjoinRoot.lift_of hx)

theorem lifts_monic (P : R[X]) (hp : P.Monic) (hd : 0 < P.natDegree)
    (I : Ideal T) [Nontrivial (T ⧸ I)] (a : R →+* T ⧸ I) :
    ∃ Q : T[X], Q.Monic ∧ 0 < Q.natDegree ∧ Q.map (Ideal.Quotient.mk I) = P.map a := by
  obtain ⟨Q,hQ,e,hq⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (f := Ideal.Quotient.mk I) ((lifts_iff_coeff_lifts _).mpr fun _ =>
      Ideal.Quotient.mk_surjective _) (hp.map a)
  refine ⟨Q,hq,?_,hQ⟩
  rwa [← hq.natDegree_map (Ideal.Quotient.mk I),hQ,hp.natDegree_map]

abbrev reduce (I : Ideal T) (Q : T[X]) : T ⧸ I →+*
    AdjoinRoot Q ⧸ (I.map (algebraMap T (AdjoinRoot Q))) :=
  Ideal.quotientMap _ _ Ideal.le_comap_map

theorem reduce_root (P : R[X]) (I : Ideal T) (a : R →+* T ⧸ I) (Q : T[X])
    (e : Q.map (Ideal.Quotient.mk I) = P.map a) :
    P.eval₂ ((reduce I Q).comp a) (Ideal.Quotient.mk _ (AdjoinRoot.root Q)) = 0 := by
  rw [← eval₂_map,← e,eval₂_map]
  let J := I.map (algebraMap T (AdjoinRoot Q))
  change Q.eval₂ ((Ideal.Quotient.mk J).comp (AdjoinRoot.of Q)) _ = 0
  rw [← Polynomial.hom_eval₂,AdjoinRoot.eval₂_root,map_zero]

end
end ConjectureE.BrauerGeometry.Quotient
