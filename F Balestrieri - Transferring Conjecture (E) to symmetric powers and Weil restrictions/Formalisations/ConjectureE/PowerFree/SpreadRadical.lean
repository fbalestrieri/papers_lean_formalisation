import ConjectureE.PowerFree.PowerFree

/-! # Spreading a reduced principal divisor from a local ring -/

open UniqueFactorizationMonoid
namespace ConjectureE.PowerFree
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A B F : Type} [CommRing A] [CommRing B] [Field F] {m : ℕ}

theorem clear_ideal_map [IsNoetherianRing A] (M : Submonoid A) (B : Type) [CommRing B]
    [Algebra A B] [IsLocalization M B] (I J : Ideal A)
    (h : I.map (algebraMap A B) ≤
      J.map (algebraMap A B)) :
    ∃ s ∈ M, ∀ x ∈ I, s * x ∈ J := by
  classical
  obtain ⟨t,ht⟩ := Ideal.fg_of_isNoetherianRing I
  have H (x : t) : ∃ s ∈ M, s * x.val ∈ J := by
    have hx : x.val ∈ I := ht ▸ Submodule.subset_span (s := (t : Set A)) x.property
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff M
      B J x.val).mp
      (h (Ideal.mem_map_of_mem (algebraMap A B) hx))
  choose u hu hu' using H
  let s := ∏ x : t, u x
  have hs : s ∈ M := M.prod_mem fun x _ => hu x
  refine ⟨s,hs,?_⟩
  rw [← ht]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    let y : t := ⟨x,hx⟩
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem u (Finset.mem_univ y)
    change s = u y * c at hc
    rw [hc,mul_right_comm]
    exact J.mul_mem_right c (hu' y)
  | zero => rw [mul_zero]; exact J.zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact J.add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul,mul_left_comm]
    exact J.mul_mem_left a hx

theorem clear_ideal [IsNoetherianRing A] (P I J : Ideal A) [P.IsPrime]
    (h : I.map (algebraMap A (Localization.AtPrime P)) ≤
      J.map (algebraMap A (Localization.AtPrime P))) :
    ∃ s ∉ P, ∀ x ∈ I, s * x ∈ J :=
  clear_ideal_map P.primeCompl (Localization.AtPrime P) I J h

theorem clear_map [Algebra A B] {s : A} (hs : IsUnit (algebraMap A B s))
    {I J : Ideal A} (h : ∀ x ∈ I, s*x ∈ J) :
    I.map (algebraMap A B) ≤ J.map (algebraMap A B) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  have hm := Ideal.mem_map_of_mem (algebraMap A B) (h x hx)
  rw [map_mul] at hm
  exact (Submodule.smul_mem_iff_of_isUnit _ hs).mp hm

theorem spread [IsNoetherianRing A] (P : Ideal A) [P.IsPrime] {r : A}
    (h : Bounded m (algebraMap A (Localization.AtPrime P) r)) :
    ∃ s ∉ P, ∀ (B : Type) [CommRing B] [Algebra A B] [IsLocalization.Away s B],
      Function.Injective (algebraMap A B) → Bounded m (algebraMap A B r) := by
  let L := Localization.AtPrime P
  obtain ⟨d,hd,hr,hb⟩ := h
  obtain ⟨⟨a,t⟩,ha⟩ := IsLocalization.surj P.primeCompl d
  change d * algebraMap A L t.val = algebraMap A L a at ha
  have ht := IsLocalization.map_units L t
  have h0 : a ≠ 0 := by
    intro e
    rw [e,map_zero] at ha
    exact hd ((ht.mul_left_eq_zero).mp ha)
  let I := Ideal.span {a}
  let J := Ideal.span {r}
  have he : I.map (algebraMap A L) = Ideal.span {d} := by
    unfold I
    rw [Ideal.map_span,Set.image_singleton,← ha,
      Ideal.span_singleton_mul_right_unit ht]
  have hi : I.radical.map (algebraMap A L) ≤ I.map (algebraMap A L) := by
    rw [IsLocalization.map_radical P.primeCompl,he,
      (isRadical_iff_span_singleton.mp hr).radical]
  have hj : (I ^ m).map (algebraMap A L) ≤ J.map (algebraMap A L) := by
    rw [Ideal.map_pow,he,Ideal.span_singleton_pow]
    unfold J
    rw [Ideal.map_span,Set.image_singleton]
    exact (Ideal.span _).span_singleton_le_iff_mem.mpr (Ideal.mem_span_singleton.mpr hb)
  obtain ⟨u,hu,hu'⟩ := clear_ideal P _ _ hi
  obtain ⟨v,hv,hv'⟩ := clear_ideal P _ _ hj
  refine ⟨u*v,P.primeCompl.mul_mem hu hv,?_⟩
  intro B _ _ _ hf
  have hm := IsLocalization.Away.algebraMap_isUnit (S := B) (u*v)
  rw [map_mul,IsUnit.mul_iff] at hm
  have h1 := clear_map hm.1 hu'
  have h2 := clear_map hm.2 hv'
  rw [IsLocalization.map_radical (Submonoid.powers (u*v))] at h1
  unfold I at h1 h2
  unfold J at h2
  rw [Ideal.map_pow,Ideal.map_span,Set.image_singleton,
    Ideal.span_singleton_pow,Ideal.map_span,Set.image_singleton] at h2
  rw [Ideal.map_span,Set.image_singleton] at h1
  exact ⟨_,(map_ne_zero_iff _ hf).mpr h0,isRadical_iff_span_singleton.mpr
    h1,Ideal.mem_span_singleton.mp
      (h2 (Ideal.mem_span_singleton_self _))⟩
end
end ConjectureE.PowerFree
