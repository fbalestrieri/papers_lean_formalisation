import ConjectureE.Ultra.UltraPolynomials
import ConjectureE.Ultra.PairCriterion

/-! # Plane curve models over varying finite fields -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {ι : Type} (U : Ultrafilter ι) (F : ι → Type) [∀ i, Field (F i)]

section Polynomials

variable {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, Nontrivial (A i)]

theorem full_degree (p : (∀ i, A i)[X]) (h : (p.map (mk U A)).Monic) :
    ∀ᶠ i in U, (coord p i).natDegree = (p.map (mk U A)).natDegree := by
  have hc : mk U A (p.coeff (p.map (mk U A)).natDegree) ≠ 0 := by
    rw [← coeff_map,h.coeff_natDegree]
    exact one_ne_zero
  filter_upwards [degree_bound U p,(nonzero_iff U A).mp hc] with i hi he
  apply natDegree_eq_of_le_of_coeff_ne_zero hi
  rw [coord,coeff_map]
  exact he

theorem monic_family (p : (Product U A)[X]) (h : p.Monic) :
    ∃ (Q : (∀ i, A i)[X]) (P : ∀ i, (A i)[X]), Q.map (mk U A) = p ∧
      (∀ i, (P i).Monic) ∧ (∀ i, (P i).natDegree = p.natDegree) ∧
      ∀ᶠ i in U, coord Q i = P i := by
  classical
  obtain ⟨Q,rfl⟩ := Polynomial.map_surjective _ (onto U A) p
  let d := (Q.map (mk U A)).natDegree
  let P (i : ι) := if (coord Q i).Monic ∧ (coord Q i).natDegree = d
    then coord Q i else X^d
  refine ⟨Q,P,rfl,?_,?_,?_⟩
  · intro i
    unfold P
    split
    · exact ‹_ ∧ _›.1
    · exact monic_X_pow _
  · intro i
    unfold P
    split
    · exact ‹_ ∧ _›.2
    · exact natDegree_X_pow _
  filter_upwards [monic_coord U Q h,full_degree U Q h] with i hm hd
  exact (if_pos ⟨hm,hd⟩).symm

omit [∀ i, Nontrivial (A i)] in
theorem ring_eval {B : ι → Type} [∀ i, CommRing (B i)] (f : ∀ i, A i →+* B i)
    (Q : (∀ i, A i)[X]) (y : ∀ i, B i) :
    eval₂ (map U f) (mk U B y) (Q.map (mk U A)) =
      mk U B (fun i => eval₂ (f i) (y i) (coord Q i)) := by
  let g : (∀ i, A i) →+* ∀ i, B i :=
    Pi.ringHom fun i => (f i).comp (Pi.evalRingHom A i)
  have he : (map U f).comp (mk U A) = (mk U B).comp g := rfl
  rw [eval₂_map,he,← eval₂_map,eval₂_at_apply]
  refine congrArg (mk U B) (funext fun i => ?_)
  rw [eval_coord,coord,Polynomial.map_map,eval_map,coord,eval₂_map]
  rfl

end Polynomials

namespace Plane
variable {R : Type} [CommRing R] [Algebra (Product U F)[X] R]
    (b : PowerBasis (Product U F)[X] R)

structure Model where
  S : ι → Type
  [ring : ∀ i, CommRing (S i)]
  [nontrivial : ∀ i, Nontrivial (S i)]
  [alg : ∀ i, Algebra (F i)[X] (S i)]
  basis : ∀ i, PowerBasis (F i)[X] (S i)
  dim : ∀ i, (basis i).dim = b.dim
  f : R →+* Product U S
  base_eq : f.comp (base (Product U F) R) =
      (map U (fun i => base (F i) (S i))).comp (standard U F)
  gen : f b.gen = mk U S (fun i => (basis i).gen)

attribute [instance] Model.ring Model.nontrivial Model.alg

theorem has_model [Nontrivial R] : Nonempty (Model U F b) := by
  let p := b.minpolyGen.map (standard U F)
  have hd : p.natDegree = b.dim :=
    (b.minpolyGen_monic.natDegree_map _).trans b.natDegree_minpolyGen
  obtain ⟨Q,P,hQ,hm,hp,h⟩ := monic_family U p (b.minpolyGen_monic.map _)
  let S (i) := AdjoinRoot (P i)
  haveI nt (i) : Nontrivial (S i) := by
    apply AdjoinRoot.nontrivial
    rw [degree_eq_natDegree (hm i).ne_zero,hp,hd]
    exact Nat.cast_ne_zero.mpr b.dim_pos.ne'
  let j := map U (fun i => base (F i) (S i))
  letI : Algebra (Product U F)[X] (Product U S) := (j.comp (standard U F)).toAlgebra
  let y := mk U S (fun i => AdjoinRoot.root (P i))
  have hy : aeval y (minpoly (Product U F)[X] b.gen) = 0 := by
    rw [← b.minpolyGen_eq,aeval_def]
    change eval₂ (j.comp (standard U F)) y b.minpolyGen = 0
    rw [← eval₂_map,show b.minpolyGen.map (standard U F) = _ from hQ.symm]
    dsimp only [j,y]
    rw [ring_eval,zero_iff]
    filter_upwards [h] with i hi
    rw [hi]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  refine ⟨{ S := S
            basis := fun i => AdjoinRoot.powerBasis' (hm i)
            dim := fun i => (AdjoinRoot.powerBasis'_dim (hm i)).trans ((hp i).trans hd)
            f := (b.lift y hy).toRingHom
            base_eq := RingHom.ext fun a => (b.lift y hy).commutes a
            gen := ?_ }⟩
  exact b.lift_gen y hy

end Plane

end
end ConjectureE.Ultra
