import ConjectureE.GeometricCohomology.Jets.PolynomialGrowth

/-! # Analytic selections among the roots of a monic polynomial -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter Polynomial
namespace Analytification.Connected

variable {m n d r : ℕ}

variable {P : Polynomial (PolyVec n)} {x : Vec n} {z : ℂ}

open scoped Classical

abbrev specialized (P : Polynomial (PolyVec n)) (x : Vec n) := P.map (MvPolynomial.eval x)
def branches (P : Polynomial (PolyVec n)) (x : Vec n) : Finset ℂ :=
  (specialized P x).roots.toFinset

theorem mem_branches (h : P.Monic) :
    z ∈ branches P x ↔ evaluate P (x,z) = 0 := by
  rw [branches,Multiset.mem_toFinset,mem_roots (h.map _).ne_zero,
    IsRoot.def,eval_map]

theorem branches_le (h : P.Monic) :
    (branches P x).card ≤ P.natDegree := by
  rw [branches,← h.natDegree_map (MvPolynomial.eval x)]
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem branches_card (h : P.Monic) (hs : (specialized P x).Separable) :
    (branches P x).card = P.natDegree := by
  rw [branches,Multiset.toFinset_card_of_nodup (nodup_roots hs),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,h.natDegree_map]

def part (P : Polynomial (PolyVec n)) (s : Set (Vec n × ℂ)) (x : Vec n) : ℂ[X] :=
  ∏ z ∈ branches P x with (x,z) ∈ s, (X - C z)

theorem part_degree (h : P.Monic) (s : Set (Vec n × ℂ)) :
    (part P s x).natDegree ≤ P.natDegree := by
  rw [part,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one]
  exact (Finset.card_filter_le ..).trans (branches_le h)

theorem part_zero (h : P.Monic) (s : Set (Vec n × ℂ)) :
    eval z (part P s x) = 0 ↔ evaluate P (x,z) = 0 ∧ (x,z) ∈ s := by
  simp only [part,eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff,
    Finset.mem_filter,mem_branches h,sub_eq_zero]
  simp [eq_comm]

theorem part_mul (h : P.Monic) (hs : (specialized P x).Separable) (s : Set (Vec n × ℂ)) :
    part P s x * part P sᶜ x = specialized P x := by
  have H := Finset.prod_filter_mul_prod_filter_not (branches P x)
    (fun z => (x,z) ∈ s) (fun z => X - C z)
  have he : (branches P x).val = (specialized P x).roots := by
    rw [branches,Multiset.toFinset_val,(nodup_roots hs).dedup]
  have H' : (∏ z ∈ branches P x, (X - C z)) = specialized P x := by
    have H'' := (IsAlgClosed.splits (specialized P x)).eq_prod_roots_of_monic (h.map _)
    rw [← he] at H''
    exact H''.symm
  simpa only [part,Set.mem_compl_iff] using H.trans H'

theorem part_growth (h : P.Monic) (s : Set (Vec n × ℂ)) (w : ℂ) :
    PolynomialGrowth (fun x => eval w (part P s x)) := by
  let b := fun x => 1 + ‖w‖ + rootBound P x
  have hb (x) : 1 ≤ b x := by unfold b; linarith [rootBound_nonneg P x,norm_nonneg w]
  have hg : PolynomialGrowth (fun x => (b x : ℂ) ^ P.natDegree) := by
    simp only [b,Complex.ofReal_add]
    exact ((PolynomialGrowth.const _).add (rootBound_growth P)).power _
  obtain ⟨d,M,hM,hg⟩ := hg
  refine ⟨d,M,hM,fun x => le_trans ?_ (hg x)⟩
  have hn := hb x
  change ‖eval w (part P s x)‖ ≤ ‖(b x : ℂ) ^ P.natDegree‖
  rw [part,eval_prod,norm_prod,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ b x)]
  let F := (branches P x).filter fun z => (x,z) ∈ s
  have H (z) (hz : z ∈ F) : ‖eval w (X - C z)‖ ≤ b x := by
    rw [eval_sub,eval_X,eval_C]
    refine (norm_sub_le ..).trans ?_
    have hr := root_norm_le h x z ((mem_branches h).mp (Finset.mem_filter.mp hz).1)
    unfold b
    linarith
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) H).trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ hn ((Finset.card_filter_le ..).trans (branches_le h))

theorem branches_at (h : P.Monic) (hs : (specialized P x).Separable) :
    ∃ b : branches P x → Vec n → ℂ,
      (∀ i, AnalyticAt ℂ (b i) x) ∧ (∀ i, b i x = i.val) ∧
        ∀ᶠ u in 𝓝 x, Function.Injective (fun i => b i u) ∧
          Finset.univ.image (fun i => b i u) = branches P u := by
  have H (i : branches P x) : ∃ f : Vec n → ℂ, AnalyticAt ℂ f x ∧ f x = i.val ∧
      ∀ᶠ u in 𝓝 x, f u ∈ branches P u := by
    have hi := (mem_branches h).mp i.property
    have he : eval₂ (RingHom.id _) i.val (specialized P x) = 0 := by
      rwa [eval₂_id,eval_map]
    have hd := hs.eval₂_derivative_ne_zero (RingHom.id _) he
    rw [eval₂_id,derivative_map,eval_map] at hd
    obtain ⟨f,hf,he,hg,_⟩ := unique_root P 1 x i.val hi hd (by simp [evaluate])
    exact ⟨f,hf,he,hg.mono fun _ hy => (mem_branches h).mpr hy.1⟩
  choose b hb he hB using H
  have hi : ∀ᶠ u in 𝓝 x, ∀ i j, b i u = b j u → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have ht := ((hb i).sub (hb j)).continuousAt.tendsto.eventually_ne
      (show b i x - b j x ≠ 0 from sub_ne_zero.mpr (by rw [he,he]; exact mt Subtype.ext hij))
    exact ht.mono fun _ hn e => False.elim (hn (sub_eq_zero.mpr e))
  refine ⟨b,hb,he,?_⟩
  filter_upwards [hi,eventually_all.mpr hB] with u hu heu
  refine ⟨fun _ _ => hu _ _,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact heu i
  · rw [Finset.card_image_of_injective _ (fun _ _ => hu _ _),Finset.card_univ,
      Fintype.card_coe,branches_card h hs]
    exact branches_le h

/-- A subset of the roots that is locally constant along the local sheets. -/
def LocalSelection (P : Polynomial (PolyVec n)) (s : Set (Vec n × ℂ)) (x : Vec n) : Prop :=
  ∀ z ∈ branches P x, ∀ᶠ u in 𝓝 (x,z), evaluate P u = 0 → (u ∈ s ↔ (x,z) ∈ s)

theorem LocalSelection.compl {s : Set (Vec n × ℂ)} (h : LocalSelection P s x) :
    LocalSelection P sᶜ x :=
  fun z hz => (h z hz).mono fun _ he hu => not_congr (he hu)

theorem part_analytic (h : P.Monic) (hs : (specialized P x).Separable)
    {s : Set (Vec n × ℂ)} (hl : LocalSelection P s x) (w : ℂ) :
    AnalyticAt ℂ (fun u => eval w (part P s u)) x := by
  obtain ⟨b,hb,he,hB⟩ := branches_at h hs
  have H (i : branches P x) : ∀ᶠ u in 𝓝 x,
      evaluate P (u,b i u) = 0 → ((u,b i u) ∈ s ↔ (x,i.val) ∈ s) := by
    have ht : Tendsto (fun u => (u,b i u)) (𝓝 x) (𝓝 (x,i.val)) := by
      rw [← he i]
      exact tendsto_id.prodMk_nhds (hb i).continuousAt.tendsto
    exact ht.eventually (hl i i.property)
  let F (i : branches P x) (u : Vec n) := if (x,i.val) ∈ s then w - b i u else 1
  have hF (i : branches P x) : AnalyticAt ℂ (F i) x := by
    by_cases hi : (x,i.val) ∈ s
    · simp only [F,if_pos hi]
      exact analyticAt_const.sub (hb i)
    · simp only [F,if_neg hi]
      exact analyticAt_const
  refine (Finset.analyticAt_prod Finset.univ (fun i _ => hF i)).congr ?_
  filter_upwards [hB,eventually_all.mpr H] with u hu heu
  rw [Finset.prod_apply,part,Finset.prod_filter,← hu.2,Finset.prod_image hu.1.injOn,eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : b i u ∈ branches P u := by rw [← hu.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  by_cases h' : (x,i.val) ∈ s <;> simp [F,heu i ((mem_branches h).mp hi),h']

end Analytification.Connected

end
end ConjectureE.GeometricCohomology.Jet
