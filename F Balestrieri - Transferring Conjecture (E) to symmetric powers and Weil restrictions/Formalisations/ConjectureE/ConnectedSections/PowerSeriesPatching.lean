import Mathlib.RingTheory.PowerSeries.Ideal

/-! # Patching powers of two coprime parameters

This is the algebraic step in the connectedness argument for projective
sections. On the X-adic thickenings of a divisor, two disjoint pieces
give compatible decompositions of powers of parameters. Applying a
linear functional and using two coprime parameters removes denominators
coefficient by coefficient.
-/

open PowerSeries
namespace ConjectureE.ConnectedSections
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {S A : Type} [CommRing S] [IsDomain S] [CommRing A] [Algebra S⟦X⟧ A]

abbrev uniformizer (S A : Type) [CommRing S] [CommRing A] [Algebra S⟦X⟧ A] : A :=
  algebraMap S⟦X⟧ A X

abbrev scalar (A : Type) [CommRing A] [Algebra S⟦X⟧ A] (x : S) : A :=
  algebraMap S⟦X⟧ A (C x)

variable {I J : Ideal A} {x y : S} {n : ℕ}

/-- A decomposition of a power modulo the two ideals. -/
structure Split (I J : Ideal A) (n : ℕ) (x : S) where
  e : ℕ
  u : A
  v : A
  left : u ∈ I ^ n
  right : v ∈ J ^ n
  eq : u + v = scalar A x ^ e

omit [IsDomain S] in
theorem split_exists (hx : scalar A x ∈ (I ⊔ J).radical) (hn : 0 < n) :
    Nonempty (Split I J n x) := by
  have E : (I ^ n ⊔ J ^ n).radical = (I ⊔ J).radical := by
    rw [Ideal.radical_sup,Ideal.radical_pow _ hn.ne',Ideal.radical_pow _ hn.ne',
      ← Ideal.radical_sup]
  rw [← E] at hx
  obtain ⟨e,he⟩ := hx
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp he
  exact ⟨⟨e,u,v,hu,hv,eq⟩⟩

omit [IsDomain S] in
theorem product_dvd (h : I * J ≤ Ideal.span {uniformizer S A}) {u v : A}
    (hu : u ∈ I ^ n) (hv : v ∈ J ^ n) : uniformizer S A ^ n ∣ u * v := by
  have H := Ideal.mul_mem_mul hu hv
  rw [← mul_pow] at H
  have hh : u * v ∈ Ideal.span {uniformizer S A} ^ n := (pow_le_pow_left' h n) H
  rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hh

omit [IsDomain S] in
theorem Split.cross (P : Split I J n x) (Q : Split I J n y)
    (h : I * J ≤ Ideal.span {uniformizer S A}) :
    uniformizer S A ^ n ∣ scalar A y ^ Q.e * P.u - scalar A x ^ P.e * Q.u := by
  rw [← P.eq,← Q.eq,show (Q.u + Q.v) * P.u - (P.u + P.v) * Q.u =
      P.u * Q.v - Q.u * P.v by ring]
  exact dvd_sub (product_dvd h P.left Q.right) (product_dvd h Q.left P.right)

omit [IsDomain S] in
theorem Split.cross_coeff (P : Split I J n x) (Q : Split I J n y)
    (h : I * J ≤ Ideal.span {uniformizer S A}) (l : A →ₗ[S⟦X⟧] S⟦X⟧)
    (i : ℕ) (hi : i < n) :
    y ^ Q.e * coeff i (l P.u) = x ^ P.e * coeff i (l Q.u) := by
  obtain ⟨a,ha⟩ := P.cross Q h
  have he := congrArg l ha
  simp only [scalar,uniformizer,← map_pow,← Algebra.smul_def,map_sub,map_smul,
    smul_eq_mul] at he
  have hz := X_pow_dvd_iff.mp (Dvd.intro (l a) he.symm) i hi
  rwa [map_sub,coeff_C_mul,coeff_C_mul,sub_eq_zero] at hz

variable [DecompositionMonoid S]

theorem patch_coeff (h : I * J ≤ Ideal.span {uniformizer S A})
    (l : A →ₗ[S⟦X⟧] S⟦X⟧) (hx : scalar A x ∈ (I ⊔ J).radical)
    (hy : scalar A y ∈ (I ⊔ J).radical) (nx : x ≠ 0) (cop : IsRelPrime x y) (i : ℕ) :
    ∃ b : S, ∀ {a : S} {n : ℕ}, i < n → ∀ P : Split I J n a,
      coeff i (l P.u) = a ^ P.e * b := by
  obtain ⟨P⟩ := split_exists hx (Nat.succ_pos i)
  obtain ⟨Q⟩ := split_exists hy (Nat.succ_pos i)
  have he := P.cross_coeff Q h l i (Nat.lt_succ_self _)
  have dvd : x ^ P.e ∣ y ^ Q.e * coeff i (l P.u) := ⟨_,he⟩
  obtain ⟨b,hb⟩ := cop.pow.dvd_of_dvd_mul_left dvd
  refine ⟨b,?_⟩
  intro a m hm W
  let V : Split I J (i+1) a := ⟨W.e,W.u,W.v,Ideal.pow_le_pow_right hm W.left,
    Ideal.pow_le_pow_right hm W.right,W.eq⟩
  apply mul_left_cancel₀ (pow_ne_zero P.e nx)
  change x ^ P.e * coeff i (l V.u) = x ^ P.e * (a ^ V.e * b)
  rw [V.cross_coeff P h l _ (Nat.lt_succ_self _),hb,mul_left_comm]

theorem patch_series (h : I * J ≤ Ideal.span {uniformizer S A})
    (l : A →ₗ[S⟦X⟧] S⟦X⟧) (hx : scalar A x ∈ (I ⊔ J).radical)
    (hy : scalar A y ∈ (I ⊔ J).radical) (nx : x ≠ 0) (cop : IsRelPrime x y) :
    ∃ b : S⟦X⟧, ∀ {a : S} {n : ℕ} (P : Split I J n a),
      X ^ n ∣ l P.u - C (a ^ P.e) * b := by
  choose b hb using patch_coeff h l hx hy nx cop
  refine ⟨PowerSeries.mk b,?_⟩
  intro a n P
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub,coeff_C_mul,coeff_mk,hb i hi P,sub_self]

end
end ConjectureE.ConnectedSections
