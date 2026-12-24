import ConjectureE.Ultra.FiniteFixedPoints

/-! # A Frobenius generator for the absolute Galois group of the residue ultraproduct -/

open Filter Module
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

theorem finite_extension (F : Type) [Field F] [Finite F] {m : ℕ} (hm : m ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Finite E) (_ : Algebra F E), finrank F E = m := by
  let p := ringChar F
  letI := Fintype.ofFinite F
  obtain ⟨_,hp,_⟩ := FiniteField.card F p
  haveI : Fact p.Prime := ⟨hp⟩
  letI := ZMod.algebra F p
  let d := finrank (ZMod p) F
  have hd : 0 < d := Module.finrank_pos
  let E := GaloisField p (d*m)
  have he : finrank (ZMod p) E = d*m := GaloisField.finrank p (mul_ne_zero hd.ne' hm)
  obtain ⟨j⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show d ∣ finrank (ZMod p) E by rw [he]; exact dvd_mul_right _ _)
  letI := j.toRingHom.toAlgebra
  haveI : IsScalarTower (ZMod p) F E := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  exact ⟨E,inferInstance,inferInstance,inferInstance,
    Nat.eq_of_mul_eq_mul_left hd ((finrank_mul_finrank (ZMod p) F E).trans he)⟩

variable {ι : Type} (U : Ultrafilter ι) (F E : ι → Type)
    [∀ i, Field (F i)] [∀ i, Finite (F i)] [∀ i, Field (E i)] [∀ i, Algebra (F i) (E i)]
    [Algebra (Product U F) (Product U E)]
    (alg : algebraMap (Product U F) (Product U E) = map U (fun i => algebraMap (F i) (E i)))

include alg in
theorem product_frobenius :
    ∃ σ : Product U E →ₐ[Product U F] Product U E,
      ∀ z, σ z = z → z ∈ (algebraMap (Product U F) (Product U E)).range := by
  letI (i : ι) := Fintype.ofFinite (F i)
  let j (i : ι) := FiniteField.frobeniusAlgHom (F i) (E i)
  let s := map U (fun i => (j i).toRingHom)
  have hs (c) : s (algebraMap (Product U F) (Product U E) c) =
      algebraMap (Product U F) (Product U E) c := by
    obtain ⟨t,rfl⟩ := onto U F c
    rw [alg,map_mk]
    exact congrArg (mk U E) (funext fun i => (j i).commutes (t i))
  refine ⟨⟨s,hs⟩,?_⟩
  intro z hz
  obtain ⟨x,rfl⟩ := onto U E z
  change mk U E (fun i => j i (x i)) = mk U E x at hz
  have he : ∀ᶠ i in U, ∃ t : F i, algebraMap (F i) (E i) t = x i := by
    filter_upwards [(eq_iff U E).mp hz] with i hi
    apply Plane.fixed_scalar
    rw [Nat.card_eq_fintype_card]
    exact hi
  classical
  let f (i : ι) := if h : ∃ t, algebraMap (F i) (E i) t = x i then h.choose else 0
  refine ⟨mk U F f,?_⟩
  rw [alg,map_mk,eq_iff]
  filter_upwards [he] with i hi
  simp only [f,dif_pos hi,hi.choose_spec]

/-- The fixed field of a Frobenius element on the algebraic closure is exactly
the ultraproduct. -/
theorem absolute_frobenius {U : Ultrafilter ℕ} (hu : U ≤ (atTop : Filter ℕ))
    (G : ℕ → Type) [∀ i, Field (G i)] [∀ i, Finite (G i)] :
    ∃ σ : Gal(AlgebraicClosure (Product U G)/Product U G),
      ∀ z, σ z = z → z ∈ (algebraMap (Product U G) (AlgebraicClosure (Product U G))).range := by
  choose D field finite ext hd using fun i => finite_extension (G i) (Nat.factorial_ne_zero i)
  let K := Product U G
  let L := Product U D
  let Ω := AlgebraicClosure K
  let j := map U (fun i => algebraMap (G i) (D i))
  letI : Algebra K L := j.toAlgebra
  obtain ⟨σ,hσ⟩ := product_frobenius U G D rfl
  have he (m : ℕ) : ∀ᶠ i in U, m.factorial ∣ finrank (G i) (D i) := by
    filter_upwards [hu (eventually_ge_atTop m)] with i hi
    rw [hd]
    exact Nat.factorial_dvd_factorial hi
  obtain ⟨g⟩ := contains_closure U G D rfl he
  letI : Algebra Ω L := g.toRingHom.toAlgebra
  haveI : IsScalarTower K Ω L := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  refine ⟨σ.restrictNormal' Ω,?_⟩
  intro z hz
  have heq : σ (g z) = g z := (σ.restrictNormal_commutes Ω z).symm.trans (congrArg g hz)
  obtain ⟨c,hc⟩ := hσ (g z) heq
  exact ⟨c,g.injective ((g.commutes c).trans hc)⟩

end
end ConjectureE.Ultra
