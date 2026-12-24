import ConjectureE.ConnectedSections.DivisorSplitting
import ConjectureE.ConnectedSections.GradedScaling
import ConjectureE.ConnectedSections.FiniteSeries

/-! # The obstruction to splitting a homogeneous section -/

open PowerSeries DirectSum
namespace ConjectureE.ConnectedSections
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {S R : Type} [CommRing S] [CommRing R] {σ : Type} [SetLike σ R] [AddSubgroupClass σ R]
    (G : ℕ → σ) [GradedRing G]

theorem scale_radical {A : Type} [CommRing A] (i : R →+* A) (v : A →+* R⟦X⟧)
    (e : ∀ a, v (i a) = scale G a) {I : Ideal R} (hI : I.IsHomogeneous G)
    {a : R} (h : i a ∈ (I.map i).radical) : a ∈ I.radical := by
  let l := (PowerSeries.map (Ideal.Quotient.mk I)).comp v
  have H : I.map i ≤ RingHom.ker l := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change l (i x) = 0
    rw [RingHom.comp_apply,e]
    exact scale_preserves G hI hx
  obtain ⟨n,hn⟩ := h
  have hh : l (i (a ^ n)) = 0 := H (by rw [map_pow]; exact hn)
  rw [RingHom.comp_apply,e] at hh
  exact ⟨n,scale_reflects G hh⟩

variable [IsDomain S] [DecompositionMonoid S] [IsNoetherianRing S]
    [IsDomain R] [IsNoetherianRing R]
    {f : R} {n : ℕ} {I J : Ideal R} {h : S →+* R} {x y : S}

theorem homogeneous_no_split (hf : f ∈ G n) (hn : 0 < n) (ne : f ≠ 0)
    (hI : I.IsHomogeneous G) (hJ : J.IsHomogeneous G)
    (prod : I * J ≤ Ideal.span {f}) (hi : f ∈ I) (hj : f ∈ J)
    (inj : Function.Injective ((Ideal.Quotient.mk (Ideal.span {f})).comp h))
    (fin : ((Ideal.Quotient.mk (Ideal.span {f})).comp h).Finite)
    (hx : h x ∈ (I ⊔ J).radical) (hy : h y ∈ (I ⊔ J).radical)
    (nx : x ≠ 0) (cop : IsRelPrime x y)
    (left : ∃ a : S, h a ∈ (I ⊔ J).radical ∧ h a ∉ I.radical)
    (right : ∃ a : S, h a ∈ (I ⊔ J).radical ∧ h a ∉ J.radical) : False := by
  obtain ⟨ρ,hc,hX⟩ := evaluate_series G h hf hn
  have nu : ¬ IsUnit (scale G f) := by
    rw [isUnit_iff_constantCoeff,← coeff_zero_eq_constantCoeff,scale_coeff,
      decompose_of_mem_ne G hf hn.ne']
    exact not_isUnit_zero
  have nz : scale G f ≠ 0 := (map_ne_zero_iff _ (scale_inj G)).mpr ne
  have inj' : Function.Injective ρ := by
    apply series_injective h f (scale G) ρ hc hX nz
    intro z hz
    apply inj
    rw [map_zero,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    exact scale_dvd G hf hz
  letI := ρ.toAlgebra
  let A := Algebra.adjoin S⟦X⟧ (Set.range (scale G))
  haveI : Module.Finite S⟦X⟧ A := finite_series h f (scale G) ρ hc hX nu fin
  let i : R →+* A := (scale G).codRestrict A (fun r => Algebra.subset_adjoin ⟨r,rfl⟩)
  have he : i f = uniformizer S A := Subtype.ext hX.symm
  have H (a : S) : i (h a) = scalar A a := Subtype.ext (hc a).symm
  have mem (a : S) (ha : h a ∈ (I ⊔ J).radical) :
      scalar A a ∈ (I.map i ⊔ J.map i).radical := by
    rw [← H,← Ideal.map_sup]
    exact Ideal.map_radical_le i (Ideal.mem_map_of_mem i ha)
  have ref {K : Ideal R} (hK : K.IsHomogeneous G) {a : S}
      (ha : h a ∉ K.radical) : scalar A a ∉ (K.map i).radical := by
    rw [← H]
    exact fun hh => ha (scale_radical G i A.val.toRingHom (fun _ => rfl) hK hh)
  obtain ⟨a,ha,na⟩ := left
  obtain ⟨b,hb,nb⟩ := right
  refine no_split (S := S) (A := A) ?_ ?_ ?_ ?_ (mem x hx) (mem y hy) nx cop
    ⟨a,mem a ha,ref hI na⟩ ⟨b,mem b hb,ref hJ nb⟩
  · exact fun _ _ e => inj' (congrArg Subtype.val e)
  · rw [← Ideal.map_mul,← he,← Set.image_singleton,← Ideal.map_span]
    exact Ideal.map_mono prod
  · rw [← he]; exact Ideal.mem_map_of_mem i hi
  · rw [← he]; exact Ideal.mem_map_of_mem i hj

omit [IsDomain R] [IsNoetherianRing R] in
theorem homogeneous_pow (hI : I.IsHomogeneous G) (m : ℕ) :
    (I ^ (m+1)).IsHomogeneous G := by
  induction m with
  | zero => simpa
  | succ m ih => rw [pow_succ]; exact ih.mul hI

omit [IsDomain R] [IsNoetherianRing R] in
theorem thickening_radical (hi : f ∈ I) (m : ℕ) :
    (I ^ (m+1) ⊔ Ideal.span {f}).radical = I.radical := by
  apply le_antisymm
  · exact Ideal.radical_mono (sup_le (Ideal.pow_le_self (Nat.succ_ne_zero _))
      ((Ideal.span_singleton_le_iff_mem I).mpr hi))
  · exact (Ideal.radical_pow I (Nat.succ_ne_zero m)).ge.trans
      (Ideal.radical_mono le_sup_left)

theorem radical_no_split (hf : f ∈ G n) (hn : 0 < n) (ne : f ≠ 0)
    (hI : I.IsHomogeneous G) (hJ : J.IsHomogeneous G)
    (prod : I * J ≤ (Ideal.span {f}).radical) (hi : f ∈ I) (hj : f ∈ J)
    (inj : Function.Injective ((Ideal.Quotient.mk (Ideal.span {f})).comp h))
    (fin : ((Ideal.Quotient.mk (Ideal.span {f})).comp h).Finite)
    (hx : h x ∈ (I ⊔ J).radical) (hy : h y ∈ (I ⊔ J).radical)
    (nx : x ≠ 0) (cop : IsRelPrime x y)
    (left : ∃ a : S, h a ∈ (I ⊔ J).radical ∧ h a ∉ I.radical)
    (right : ∃ a : S, h a ∈ (I ⊔ J).radical ∧ h a ∉ J.radical) : False := by
  let F := Ideal.span {f}
  have hF : F.IsHomogeneous G := Ideal.homogeneous_span G _ (by
    rintro a (rfl : a = f)
    exact ⟨n,hf⟩)
  obtain ⟨m,hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg prod (IsNoetherian.noetherian _)
  let U := I ^ (m+1) ⊔ F
  let V := J ^ (m+1) ⊔ F
  have E : U.radical = I.radical := thickening_radical hi m
  have D : V.radical = J.radical := thickening_radical hj m
  have T : (U ⊔ V).radical = (I ⊔ J).radical := by rw [Ideal.radical_sup,E,D,← Ideal.radical_sup]
  refine homogeneous_no_split G hf hn ne ((homogeneous_pow G hI m).sup hF)
    ((homogeneous_pow G hJ m).sup hF) ?_ ?_ ?_ inj fin ?_ ?_ nx cop ?_ ?_
  · rw [Ideal.sup_mul,Ideal.mul_sup,← mul_pow]
    exact sup_le (sup_le ((Ideal.pow_le_pow_right (Nat.le_succ m)).trans hm)
      Ideal.mul_le_left) Ideal.mul_le_right
  · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f))
  · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f))
  · rw [T]; exact hx
  · rw [T]; exact hy
  · rw [T,E]; exact left
  · rw [T,D]; exact right

end
end ConjectureE.ConnectedSections
