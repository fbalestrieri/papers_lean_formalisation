import ConjectureE.Ultra.UltraHenselian
import Mathlib.FieldTheory.Isaacs
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Algebraic closures in ultraproducts of finite extensions -/

open Filter Polynomial Module
namespace ConjectureE.Ultra
noncomputable section

/-- A finite field extension whose degree is divisible by all
positive integers up to the degree of a polynomial contains a root. -/
theorem finite_root {F E : Type} [Field F] [Field E] [Algebra F E] [Finite E]
    {p : F[X]} (hp : 0 < p.natDegree) (e : p.natDegree.factorial ∣ finrank F E) :
    ∃ x : E, aeval x p = 0 := by
  obtain ⟨g,hg,hgp⟩ := exists_irreducible_of_natDegree_pos hp
  haveI : Fact (Irreducible g) := ⟨hg⟩
  have h : finrank F (AdjoinRoot g) ∣ finrank F E := by
    rw [(AdjoinRoot.powerBasis hg.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
    exact (Nat.dvd_factorial hg.natDegree_pos
      (natDegree_le_of_dvd hgp (ne_zero_of_natDegree_gt hp))).trans e
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd h
  refine ⟨i (AdjoinRoot.root g),?_⟩
  obtain ⟨f,rfl⟩ := hgp
  rw [map_mul,aeval_algHom_apply,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,map_zero,zero_mul]

variable {ι : Type} (U : Ultrafilter ι) (F E : ι → Type)
    [∀ i, Field (F i)] [∀ i, Field (E i)] [∀ i, Algebra (F i) (E i)]

def extMap : (∀ i, F i) →+* ∀ i, E i :=
  Pi.ringHom fun i => (algebraMap (F i) (E i)).comp (Pi.evalRingHom F i)

theorem ext_eval (p : Polynomial (∀ i, F i)) (x : ∀ i, E i) (i : ι) :
    ((p.map (extMap F E)).eval x) i = aeval (x i) (coord p i) := by
  rw [eval_coord,coord,Polynomial.map_map,eval_map,aeval_def,coord,eval₂_map]
  rfl

variable [Algebra (Product U F) (Product U E)]
    (alg : algebraMap (Product U F) (Product U E) = map U (fun i => algebraMap (F i) (E i)))

include alg in
theorem ext_eval_mk (p : Polynomial (∀ i, F i)) (x : ∀ i, E i) :
    aeval (mk U E x) (p.map (mk U F)) =
      mk U E (fun i => aeval (x i) (coord p i)) := by
  have e : (map U (fun i => algebraMap (F i) (E i))).comp (mk U F) =
      (mk U E).comp (extMap F E) := rfl
  rw [aeval_def,alg,eval₂_map,e,← eval₂_map,eval₂_at_apply]
  exact congrArg (mk U E) (funext (ext_eval F E p x))

variable [∀ i, Finite (E i)]

include alg in
/-- Eventual divisibility by each fixed factorial suffices to realize
an algebraic closure inside the extension of ultraproducts. -/
theorem contains_closure
    (hd : ∀ m : ℕ, ∀ᶠ i in U, m.factorial ∣ finrank (F i) (E i)) :
    Nonempty (AlgebraicClosure (Product U F) →ₐ[Product U F] Product U E) := by
  apply Field.nonempty_algHom_of_exists_root
  intro z
  let f := minpoly (Product U F) z
  have hi := Algebra.IsIntegral.isIntegral (R := Product U F) z
  have hf : 0 < f.natDegree := minpoly.natDegree_pos hi
  obtain ⟨p,hp⟩ := Polynomial.map_surjective _ (onto U F) f
  have hc : mk U F (p.coeff f.natDegree) ≠ 0 := by
    rw [← coeff_map,hp]
    exact leadingCoeff_ne_zero.mpr (minpoly.ne_zero hi)
  have ex : ∀ᶠ i in U, ∃ y : E i, aeval y (coord p i) = 0 := by
    filter_upwards [hd f.natDegree,degree_bound U p,(nonzero_iff U F).mp hc] with i h d c
    rw [hp] at d
    have e : (coord p i).natDegree = f.natDegree := by
      apply natDegree_eq_of_le_of_coeff_ne_zero d
      rw [coord,coeff_map]
      exact c
    exact finite_root (by rw [e]; exact hf) (by rw [e]; exact h)
  obtain ⟨x,hx⟩ := choose_eventually U ex
  refine ⟨mk U E x,?_⟩
  change aeval (mk U E x) f = 0
  rw [← hp,ext_eval_mk U F E alg,zero_iff]
  exact hx

end
end ConjectureE.Ultra
