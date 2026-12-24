import Transfer.BrauerFrobenius

/-! # Detection of cyclic Brauer classes after taking the trace -/
open NumberField Ideal Filter IsDedekindDomain WithZero
open scoped Pointwise
namespace ConjectureE.Transfer.CyclicDetection
open PrimeDensity SheafLift SheafLift.Cyclic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {E B : Type} [Field E] [NumberField E] [Field B] [NumberField B]

variable {G : Type} [Group G] [Finite G] {n : ℕ} [NeZero n]

/-- The order map changes the cyclic factor set to an integral cocycle.
It cannot be a coboundary even when the character has nontrivial kernel. -/
theorem carry_obstruction (hn : 1 < n) (χ : G →* Label n) (g : G)
    (hg : χ g = Multiplicative.ofAdd 1) (v : G → ℤ)
    (h : ∀ t, v g + v t = v (g*t) - (carry (χ g) (χ t) : ℤ)) : False := by
  let a := fun t => (n : ℤ) * v t + digit (χ t)
  have he (t : G) : a g + a t = a (g*t) := by
    have H := carry_eq (χ g) (χ t)
    have hc : (digit (χ g * χ t) : ℤ) + (n : ℤ) * carry (χ g) (χ t) =
        digit (χ g) + (digit (χ t) : ℤ) := by exact_mod_cast H
    have hv := congrArg (fun z : ℤ => (n : ℤ)*z) (h t)
    dsimp only at hv
    rw [mul_add,mul_sub] at hv
    unfold a
    rw [map_mul]
    omega
  letI := Fintype.ofFinite G
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => he t)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    show ∑ t, a (g*t) = ∑ t, a t from Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)] at H
  have hzero : (Fintype.card G : ℤ) * a g = 0 := by
    rw [← nsmul_eq_mul]
    exact add_eq_right.mp H
  have hz := (mul_eq_zero.mp hzero).resolve_left (Int.natCast_ne_zero.mpr Fintype.card_ne_zero)
  have one : digit (χ g) = 1 := by
    rw [hg]
    exact (ZMod.val_one_eq_one_mod n).trans (Nat.mod_eq_of_lt hn)
  unfold a at hz
  rw [one,Nat.cast_one] at hz
  have hd : (n : ℤ) ∣ 1 := ⟨-v g,by rw [mul_neg]; omega⟩
  have d : n ∣ 1 := by exact_mod_cast hd
  exact hn.not_ge (Nat.le_of_dvd Nat.one_pos d)

variable {F : Type} [Field F] [Algebra F B] [FiniteDimensional F B] [IsGalois F B]
  {I : Type} [Fintype I]

omit [NumberField B] in
/-- Subtraction of cohomology classes divides their factor sets. -/
theorem defect_div {a b : FieldH2 F} {c d : Gal(B/F) → Gal(B/F) → Bˣ}
    (h : FieldDefect a c) (h' : FieldDefect b d) :
    FieldDefect (a-b) (fun g l => c g l / d g l) := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨y,hy,h'⟩ := h'
  refine ⟨x-y,(map_sub (cohomMap _) x y).trans (congrArg₂ (· - ·) hx hy),?_⟩
  simp_rw [map_sub,unit_div]
  exact difference h h'

/-- The factor set obtained by summing the conjugate cyclic classes. -/
def factor (ι : I → E →ₐ[ℚ] B) (χ : I → G →* Label n)
    (u : Eˣ) (g h : G) : Bˣ :=
  ∏ i, (Units.map (ι i).toMonoidHom u) ^ carry (χ i g) (χ i h)

omit [Finite G] [NeZero n] in
theorem factor_value (ι : I → E →ₐ[ℚ] B) (χ : I → G →* Label n)
    (u : Eˣ) (g h : G) (P : HeightOneSpectrum (𝓞 B)) (i : I)
    (ho : ∀ j, j ≠ i → P.valuation B (ι j u) = 1) :
    P.valuation B (factor ι χ u g h).val =
      P.valuation B (ι i u) ^ carry (χ i g) (χ i h) := by
  rw [factor,Units.coe_prod,map_prod,Finset.prod_eq_single i]
  · rw [Units.val_pow_eq_pow_val,map_pow]
    rfl
  · intro j _ hj
    rw [Units.val_pow_eq_pow_val,map_pow]
    change P.valuation B (ι j u) ^ _ = _
    rw [ho j hj,one_pow]
  simp

/-- If the initial character is nontrivial and the comparison character
is trivial on the same element, then the family of differences of
conjugate sums has infinite image. -/
theorem infinite_factors [IsGalois ℚ B] [Algebra ℚ F] [IsScalarTower ℚ F B]
    (hn : 1 < n) (ι : I → E →ₐ[ℚ] B) (hi : Function.Injective ι)
    (χ ξ : I → Gal(B/F) →* Label n) (i : I) (g : Gal(B/F))
    (hg : ∀ x, g (ι i x) = ι i x)
    (hc : χ i g = Multiplicative.ofAdd 1) (hz : ξ i g = 1)
    (b : Eˣ → FieldH2 F) (hb : ∀ u, FieldDefect (b u)
      (fun s t => factor ι χ u s t / factor ι ξ u s t)) :
    Infinite (Set.range b) := by
  classical
  refine ⟨fun hf => ?_⟩
  let v : Set.range b → Eˣ := Function.surjInv (Set.rangeFactorization_surjective (f := b))
  have H : ∀ᶠ p : Nat.Primes in cofinite, ∀ y : Set.range b, ∀ j : I,
      ∀ P : HeightOneSpectrum (𝓞 B), P.asIdeal ∈ overPrimes B p →
        P.valuation B (ι j (v y)) = 1 :=
    eventually_all.mpr fun y => eventually_all.mpr fun j =>
      avoids ((map_ne_zero _).mpr (v y).ne_zero)
  obtain ⟨p,⟨P,hP,hval,u,hu,ho⟩,good⟩ :=
    ((isolate (ι i) (g.restrictScalars ℚ) hg).and_eventually H).exists
  let y := Set.rangeFactorization b u
  have he : b (v y) = b u :=
    congrArg Subtype.val (Function.surjInv_eq (Set.rangeFactorization_surjective (f := b)) y)
  obtain ⟨a,ha⟩ := (defect_div (hb u) (hb (v y))).zero_iff.mp (sub_eq_zero.mpr he.symm)
  have ho' (j : I) (hj : j ≠ i) := ho _ (hi.ne hj)
  have hgood (j : I) := good y j P hP
  have hz' (t : Gal(B/F)) : carry (ξ i g) (ξ i t) = 0 := by
    rw [hz]
    change ((0 : ZMod n).val + (ξ i t).toAdd.val) / n = 0
    rw [ZMod.val_zero,zero_add]
    exact Nat.div_eq_of_lt (ZMod.val_lt _)
  apply carry_obstruction hn (χ i) g hc (fun t => WithZero.log (P.valuation B (a t).val))
  intro t
  have e := congrArg (P.valuation B) (ha g t)
  dsimp only at e
  change ∀ x, P.valuation B (g x) = P.valuation B x at hval
  rw [map_mul,map_mul,hval (a t).val,Units.val_div_eq_div_val,Units.val_div_eq_div_val,
    Units.val_div_eq_div_val,map_div₀,map_div₀,map_div₀,
    factor_value ι χ u g t P i ho',factor_value ι ξ u g t P i ho',
    factor_value ι χ (v y) g t P i (fun j _ => hgood j),
    factor_value ι ξ (v y) g t P i (fun j _ => hgood j),hu,hgood,hz',
    pow_zero,one_pow,one_pow,div_one,div_one,div_one] at e
  have ne (s) := (map_ne_zero (P.valuation B)).mpr (a s).ne_zero
  have l := congrArg WithZero.log e
  rw [WithZero.log_mul (ne _) (ne _),WithZero.log_mul (pow_ne_zero _ exp_ne_zero) (ne _),
    WithZero.log_pow,WithZero.log_exp,nsmul_eq_mul] at l
  omega

end
end ConjectureE.Transfer.CyclicDetection
