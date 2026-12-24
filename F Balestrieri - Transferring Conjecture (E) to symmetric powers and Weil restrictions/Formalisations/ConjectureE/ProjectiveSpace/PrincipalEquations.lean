import ConjectureE.ProjectiveSpace.AffineCoordinates

/-! # Clearing denominators on a finite set of affine charts -/

open AlgebraicGeometry CategoryTheory
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

/-- Affine charts with intersections, and their rings with restriction maps. -/
structure ChartRings (S : Type) [SemilatticeInf S] where
  ring : S → CommRingCat
  res : ∀ {U V : S}, U ≤ V → ring V →+* ring U
  res_id : ∀ U, res (le_refl U) = RingHom.id _
  res_comp : ∀ {U V W} (h : U ≤ V) (g : V ≤ W), (res h).comp (res g) = res (h.trans g)

theorem ChartRings.res_res {S : Type} [SemilatticeInf S] (D : ChartRings S)
    {U V W : S} (h : U ≤ V) (g : V ≤ W) (x : D.ring W) :
    D.res h (D.res g x) = D.res (h.trans g) x :=
  DFunLike.congr_fun (D.res_comp h g) x

/-- The equation on chart i for the complement of chart j is s i j.
They transform as ratios of homogeneous coordinates. -/
structure Equations {S : Type} [SemilatticeInf S] (D : ChartRings S) (I : Type) where
  U : I → S
  s : ∀ i : I, I → D.ring (U i)
  diag : ∀ i, s i i = 1
  cocycle : ∀ (i j k : I) {V : S} (hi : V ≤ U i) (hj : V ≤ U j),
    D.res hi (s i j) * D.res hj (s j k) = D.res hi (s i k)
  loc : ∀ (i j : I) {V : S} (hi : V ≤ U i),
    @IsLocalization.Away _ _ (D.res hi (s i j)) (D.ring (V ⊓ U j)) _
      (D.res (inf_le_left : V ⊓ U j ≤ V)).toAlgebra

namespace Equations

variable {S I : Type} [SemilatticeInf S] {D : ChartRings S} (L : Equations D I)

abbrev R (i : I) := D.ring (L.U i)

/-- Local representatives of a section of the d-th power. -/
def Compatible (d : ℕ) (b : ∀ i, L.R i) : Prop :=
  ∀ (i j : I) {V : S} (hi : V ≤ L.U i) (hj : V ≤ L.U j),
    D.res hi (b i) = D.res hi (L.s i j) ^ d * D.res hj (b j)

theorem coord_compatible (d : ℕ) (k : I) :
    L.Compatible d (fun i => L.s i k ^ d) := by
  intro i j V hi hj
  rw [map_pow, map_pow, ← mul_pow, L.cocycle i j k hi hj]

theorem Compatible.mul {d e : ℕ} {a b : ∀ i, L.R i} (ha : L.Compatible d a)
    (hb : L.Compatible e b) : L.Compatible (d+e) (fun i => a i * b i) := by
  intro i j V hi hj
  rw [map_mul, map_mul, ha i j hi hj, hb i j hi hj, pow_add]
  ac_rfl

theorem clear_one (i j : I) (a : L.R j) :
    ∃ n : ℕ, ∀ d ≥ n, ∃ b : L.R i, ∀ {V : S} (hi : V ≤ L.U i) (hj : V ≤ L.U j),
      D.res hi b = D.res hi (L.s i j) ^ d * D.res hj a := by
  let W := L.U i ⊓ L.U j
  let r := D.res (inf_le_left : W ≤ L.U i)
  let t := D.res (inf_le_right : W ≤ L.U j)
  letI := r.toAlgebra
  haveI : IsLocalization.Away (L.s i j) (D.ring W) := by
    have e := L.loc i j (le_refl _)
    rw [D.res_id, RingHom.id_apply] at e
    exact e
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj (L.s i j) (t a)
  change t a * r (L.s i j) ^ n = r b at hb
  refine ⟨n, fun d hd => ⟨L.s i j ^ (d-n) * b, ?_⟩⟩
  intro V hi hj
  have h := congrArg (D.res (le_inf hi hj)) hb
  simp only [r, t, map_mul, map_pow, ChartRings.res_res] at h
  change D.res hj a * D.res hi (L.s i j) ^ n = D.res hi b at h
  rw [map_mul, map_pow, ← h, ← Nat.sub_add_cancel hd, Nat.add_sub_cancel, pow_add]
  ac_rfl

/-- Pairwise errors in the extensions vanish after multiplying by a further
power. This step works even in the presence of zero divisors. -/
theorem clear_error (j : I) (a : L.R j) (d : ℕ) (b : ∀ i, L.R i)
    (hb : ∀ i {V : S} (hi : V ≤ L.U i) (hj : V ≤ L.U j),
      D.res hi (b i) = D.res hi (L.s i j) ^ d * D.res hj a) (i k : I) :
    ∃ n : ℕ, ∀ e ≥ n, ∀ {V : S} (hi : V ≤ L.U i) (hk : V ≤ L.U k),
      D.res hi (L.s i j) ^ e * D.res hi (b i) =
      D.res hi (L.s i j) ^ e * (D.res hi (L.s i k) ^ d * D.res hk (b k)) := by
  let W := L.U i ⊓ L.U k
  let hi : W ≤ L.U i := inf_le_left
  let hk : W ≤ L.U k := inf_le_right
  let r := D.res (inf_le_left : W ⊓ L.U j ≤ W)
  letI := r.toAlgebra
  haveI := L.loc i j hi
  have he : r (D.res hi (b i)) = r (D.res hi (L.s i k) ^ d * D.res hk (b k)) := by
    simp only [r, map_mul, map_pow, ChartRings.res_res]
    rw [hb i _ inf_le_right, hb k _ inf_le_right, ← mul_assoc, ← mul_pow, L.cocycle i k j]
  obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq (S := D.ring (W ⊓ L.U j))
    (D.res hi (L.s i j)) he
  refine ⟨n, ?_⟩
  intro e h V h₁ h₂
  have ht := congrArg (D.res (le_inf h₁ h₂)) hn
  simp only [W, map_mul, map_pow, ChartRings.res_res] at ht
  rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, mul_assoc, ht]

theorem extend [Finite I] (j : I) (a : L.R j) :
    ∃ n : ℕ, ∀ m ≥ n, ∃ y : ∀ i, L.R i, L.Compatible m y ∧ y j = a := by
  choose N hN using fun i => L.clear_one i j a
  obtain ⟨d,hd⟩ := Finite.exists_le N
  choose b hb using fun i => hN i d (hd i)
  choose E hE using fun p : I × I => L.clear_error j a d b hb p.1 p.2
  obtain ⟨e,he⟩ := Finite.exists_le E
  refine ⟨d+e, ?_⟩
  intro m hm
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ m by omega)
  refine ⟨fun i => L.s i j ^ l * b i, ?_, ?_⟩
  · intro i k V hi hk
    have err := hE (i,k) l (le_trans (he (i,k)) (by omega)) hi hk
    dsimp only at err
    rw [map_mul, map_pow, map_mul, map_pow, err, pow_add, ← L.cocycle i k j hi hk,
      mul_pow]
    rw [← mul_assoc, mul_comm _ (D.res hi (L.s i k) ^ d), mul_assoc, mul_assoc, mul_assoc]
  · have eq := hb j (le_refl _) (le_refl _)
    simpa [L.diag, D.res_id] using eq

variable {k A : Type} [Field k] [CommRing A]

theorem finite_generators (c : k →+* A) (hf : c.FiniteType) :
    ∃ (T : Finset A) (v : T → A), Function.Surjective (MvPolynomial.eval₂Hom c v) := by
  letI := c.toAlgebra
  obtain ⟨T,f,hs⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp hf
  refine ⟨T, f ∘ MvPolynomial.X, ?_⟩
  rw [MvPolynomial.aeval_unique f] at hs
  exact hs

theorem eval_surj_of_subfamily {T J : Type} (c : k →+* A) (v : T → A) (w : J → A)
    (hs : Function.Surjective (MvPolynomial.eval₂Hom c v)) (r : T → J) (hr : ∀ t, w (r t) = v t) :
    Function.Surjective (MvPolynomial.eval₂Hom c w) := by
  let f := MvPolynomial.eval₂Hom (MvPolynomial.C (R := k)) (MvPolynomial.X ∘ r)
  have he : (MvPolynomial.eval₂Hom c w).comp f = MvPolynomial.eval₂Hom c v :=
    MvPolynomial.ringHom_ext (by simp [f]) (by simp [f,hr])
  intro a
  obtain ⟨t,rfl⟩ := hs a
  exact ⟨f t, DFunLike.congr_fun he t⟩

/-- Finitely many affine generators extend in one common positive degree,
including a power of a prescribed section as a coordinate. -/
theorem coordinates_with_section [Finite I] {d₀ : ℕ} (hd₀ : 0 < d₀)
    {a₀ : ∀ i, L.R i} (ha₀ : L.Compatible d₀ a₀)
    (c : ∀ i, k →+* L.R i) (hf : ∀ i, (c i).FiniteType) :
    ∃ (d n : ℕ) (u : I → Fin (n+1)) (v : ∀ i, Fin (n+1) → L.R i),
      0 < d ∧ (∀ t, L.Compatible d (fun i => v i t)) ∧
        (∀ i j, v i (u j) = L.s i j ^ d) ∧
        (∀ i, Function.Surjective (MvPolynomial.eval₂Hom (c i) (v i))) ∧
        ∃ (t : Fin (n+1)) (e : ℕ), 0 < e ∧ d = d₀ * e ∧ ∀ i, v i t = a₀ i ^ e := by
  classical
  choose T a ha using fun i => finite_generators (c i) (hf i)
  let J := Σ i, ↥(T i)
  choose N hN using fun j : J => L.extend j.1 (a j.1 j.2)
  obtain ⟨m,hm⟩ := Finite.exists_le N
  let d := d₀ * (m+1)
  have big : m < d := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hd₀)
  choose w hw using fun j => hN j d ((hm j).trans big.le)
  let C := I ⊕ J
  letI := Fintype.ofFinite C
  let e : Option C ≃ Fin (Fintype.card C + 1) := Fintype.equivFinOfCardEq Fintype.card_option
  let b : Option C → ∀ i, L.R i
    | none => fun i => a₀ i ^ (m+1)
    | some (.inl j) => fun i => L.s i j ^ d
    | some (.inr j) => w j
  refine ⟨d, _, fun i => e (some (.inl i)), fun i t => b (e.symm t) i,
    (Nat.zero_le m).trans_lt big, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨u,rfl⟩ := e.surjective t
    simp only [e.symm_apply_apply]
    rcases u with _|⟨j|j⟩
    · intro i j V hi hj
      simp only [b,d,map_pow,ha₀ i j hi hj,mul_pow,pow_mul]
    · exact L.coord_compatible d j
    · exact (hw j).1
  · intro i j
    simp only [e.symm_apply_apply]
    rfl
  · intro i
    refine eval_surj_of_subfamily _ _ _ (ha i) (fun t => e (some (.inr ⟨i,t⟩))) ?_
    intro t
    simp only [e.symm_apply_apply]
    exact (hw ⟨i,t⟩).2
  · exact ⟨e none,m+1,Nat.succ_pos _,rfl,fun i => by simp [b]⟩

/-- Finitely many affine generators extend in one common positive degree,
together with powers of all the original equations. -/
theorem coordinates [Finite I] (c : ∀ i, k →+* L.R i) (hf : ∀ i, (c i).FiniteType) :
    ∃ (d n : ℕ) (u : I → Fin (n+1)) (v : ∀ i, Fin (n+1) → L.R i),
      0 < d ∧ (∀ t, L.Compatible d (fun i => v i t)) ∧
        (∀ i j, v i (u j) = L.s i j ^ d) ∧
        (∀ i, Function.Surjective (MvPolynomial.eval₂Hom (c i) (v i))) := by
  have hz : L.Compatible 1 (fun _ => 0) := by intro i j V hi hj; simp
  obtain ⟨d,n,u,v,hd,hv,he,hs,_⟩ := L.coordinates_with_section Nat.zero_lt_one hz c hf
  exact ⟨d,n,u,v,hd,hv,he,hs⟩

end Equations
end
end ConjectureE.ProjectiveSpace
