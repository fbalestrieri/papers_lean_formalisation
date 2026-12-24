import ConjectureE.ConnectedSections.ProjectiveVanishing
import ConjectureE.ConnectedSections.QuotientGrading

/-! # Connectedness of hypersurface sections of integral projective varieties -/

open ProjectiveSpectrum
namespace ConjectureE.ConnectedSections
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] {σ : Type} [SetLike σ R] [AddSubgroupClass σ R]
    {G : ℕ → σ} [GradedRing G] {s t : Set (ProjectiveSpectrum G)}

variable {k : Type} [Field k] [Algebra k R] [Algebra.FiniteType k R] {n : ℕ}

theorem map_section_radical (K : Ideal R) (f : R) :
    (K ⊔ Ideal.span {f}).radical.map (Ideal.Quotient.mk K) ≤
      (Ideal.span {Ideal.Quotient.mk K f}).radical := by
  refine (Ideal.map_radical_le _).trans ?_
  rw [Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq,Ideal.map_span,Set.image_singleton]

theorem cone_quotient (e : R →ₐ[k] k) (he : RingHom.ker e = vertex G)
    {K : Ideal R} [K.IsPrime] (hK : K.IsHomogeneous G)
    (hh : 3 ≤ ((vertex G).map (Ideal.Quotient.mk K)).height)
    {f : R} (hf : f ∈ G n) (hn : 0 < n) (ne : f ∉ K)
    {I J P Q : Ideal R} (hI : I.IsHomogeneous G) (hJ : J.IsHomogeneous G)
    (ki : K ≤ I) (kj : K ≤ J)
    (prod : I * J ≤ (K ⊔ Ideal.span {f}).radical) (hi : f ∈ I) (hj : f ∈ J)
    (sum : vertex G ≤ (I ⊔ J).radical)
    [P.IsPrime] [Q.IsPrime] (hP : I ≤ P) (hQ : J ≤ Q)
    (lp : P < vertex G) (lq : Q < vertex G) : False := by
  let q := Ideal.Quotient.mk K
  have kv : K ≤ RingHom.ker e := he.symm ▸ ki.trans (hP.trans lp.le)
  let d := Ideal.Quotient.liftₐ K e (fun _ hx => RingHom.mem_ker.mp (kv hx))
  have hd : RingHom.ker d = (vertex G).map q := by
    have H : Ideal.comap q (RingHom.ker d) = vertex G := by rw [← he]; rfl
    rw [← H,Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  have hv : f ∈ vertex G := HomogeneousIdeal.mem_irrelevant_of_mem G hn hf
  letI := gradedRing G K hK
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime (ki.trans hP)
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime (kj.trans hQ)
  refine cone_no_split (grading G K) (f := q f) (n := n) (show q f ∈ grading G K n from ⟨f,hf,rfl⟩) hn
    (mt Ideal.Quotient.eq_zero_iff_mem.mp ne) d
    (RingHom.mem_ker.mp (hd.symm ▸ Ideal.mem_map_of_mem q hv)) (hd.symm ▸ hh)
    (homogeneous_map G K hI) (homogeneous_map G K hJ)
    ?_ (Ideal.mem_map_of_mem q hi) (Ideal.mem_map_of_mem q hj)
    ?_ (Ideal.map_mono hP) (Ideal.map_mono hQ) ?_ ?_
  · rw [← Ideal.map_mul]
    exact (Ideal.map_mono prod).trans (map_section_radical K f)
  · rw [hd,← Ideal.map_sup]
    exact (Ideal.map_mono sum).trans (Ideal.map_radical_le q)
  · rw [hd]
    exact quotient_strict (ki.trans hP) lp
  · rw [hd]
    exact quotient_strict (kj.trans hQ) lq

theorem van_section {f : R} (h : t ⊆ s ∩ zeroLocus G {f}) : van s ≤ van t ∧ f ∈ van t :=
  ⟨van_antitone fun _ hx => (h hx).1,
    (mem_vanishingIdeal _ _).mpr fun _ hx => (h hx).2 (Set.mem_singleton f)⟩

theorem section_homogeneous {f : R} (hf : f ∈ G n) :
    (van s ⊔ Ideal.span {f}).IsHomogeneous G := by
  apply (vanishingIdeal s).isHomogeneous.sup
  apply Ideal.homogeneous_span
  rintro _ rfl
  exact ⟨n,hf⟩

theorem section_preconnected (e : R →ₐ[k] k) (he : RingHom.ker e = vertex G)
    (h0 : ∀ a ∈ G 0, a = 0 ∨ IsUnit a) (hs : IsClosed s) (ir : IsIrreducible s)
    (dim : 2 ≤ topologicalKrullDim s) {f : R} (hf : f ∈ G n) (hn : 0 < n) :
    IsPreconnected (s ∩ zeroLocus G {f}) := by
  by_cases ne : f ∈ van s
  · have H : s ⊆ zeroLocus G {f} := fun x hx =>
      Set.singleton_subset_iff.mpr ((mem_vanishingIdeal _ _).mp ne x hx)
    rw [Set.inter_eq_self_of_subset_left H]
    exact ir.isConnected.2
  haveI : (vertex G).IsPrime := he ▸ RingHom.ker_isPrime e
  haveI := van_prime ir
  rw [isPreconnected_closed_iff]
  intro a b ha hb h hA hB
  let z := s ∩ zeroLocus G {f}
  have hz : IsClosed z := hs.inter (isClosed_zeroLocus _ _)
  have va := van_section (s := s) (f := f) (t := z ∩ a) Set.inter_subset_left
  have vb := van_section (s := s) (f := f) (t := z ∩ b) Set.inter_subset_left
  have prod : van (z ∩ a) * van (z ∩ b) ≤ (van s ⊔ Ideal.span {f}).radical := by
    refine radical_of_locus (section_homogeneous hf)
      (Ideal.mul_le_right.trans (van_vertex h0 hA).le) ?_
    rw [zeroLocus_sup_ideal,zeroLocus_span,van_closed hs,zeroLocus_mul_ideal,
      van_closed (hz.inter ha),van_closed (hz.inter hb),← Set.inter_union_distrib_left]
    exact fun _ hx => ⟨hx,h hx⟩
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,hy⟩ := hB
  haveI := van_prime (isIrreducible_singleton (x := x))
  haveI := van_prime (isIrreducible_singleton (x := y))
  by_contra dis
  have d : Disjoint (z ∩ a) (z ∩ b) := Set.disjoint_left.mpr
    fun t h₁ h₂ => dis ⟨t,h₁.1,h₁.2,h₂.2⟩
  exact cone_quotient e he (vanishingIdeal s).isHomogeneous (vertex_height h0 hs dim)
    hf hn ne (vanishingIdeal (z ∩ a)).isHomogeneous (vanishingIdeal (z ∩ b)).isHomogeneous
    va.1 vb.1 prod va.2 vb.2 (vertex_of_disjoint (hz.inter ha) (hz.inter hb) d)
    (van_antitone (Set.singleton_subset_iff.mpr hx))
    (van_antitone (Set.singleton_subset_iff.mpr hy))
    (van_vertex h0 (Set.singleton_nonempty x)) (van_vertex h0 (Set.singleton_nonempty y))

theorem section_nonempty [IsNoetherianRing R] [Ideal.IsPrime (vertex G)]
    (h0 : ∀ a ∈ G 0, a = 0 ∨ IsUnit a) (hs : IsClosed s) (ne : s.Nonempty)
    (dim : 2 ≤ topologicalKrullDim s) {f : R} (hf : f ∈ G n) (hn : 0 < n) :
    (s ∩ zeroLocus G {f}).Nonempty := by
  by_contra dis
  have H : vertex G ≤ (van s ⊔ Ideal.span {f}).radical := by
    refine radical_of_locus (section_homogeneous hf) le_rfl ?_
    rw [zeroLocus_sup_ideal,zeroLocus_span,van_closed hs]
    exact fun x hx => (dis ⟨x,hx⟩).elim
  let q := Ideal.Quotient.mk (van s)
  have L := (Ideal.map_mono H).trans (map_section_radical (van s) f)
  have hP := Ideal.isPrime_map_quotientMk_of_isPrime (van_vertex h0 ne).le
  have hM : (vertex G).map q ∈ (Ideal.span {q f}).minimalPrimes := by
    refine ⟨⟨hP,(Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem q
      (HomogeneousIdeal.mem_irrelevant_of_mem G hn hf))⟩,?_⟩
    exact fun _ h _ => L.trans ((Ideal.radical_mono h.2).trans h.1.radical.le)
  have B := (vertex_height h0 hs dim).trans
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hM)
  norm_num at B

theorem section_connected (e : R →ₐ[k] k) (he : RingHom.ker e = vertex G)
    (h0 : ∀ a ∈ G 0, a = 0 ∨ IsUnit a) (hs : IsClosed s) (ir : IsIrreducible s)
    (dim : 2 ≤ topologicalKrullDim s) {f : R} (hf : f ∈ G n) (hn : 0 < n) :
    IsConnected (s ∩ zeroLocus G {f}) := by
  haveI := Algebra.FiniteType.isNoetherianRing k R
  haveI : (vertex G).IsPrime := he ▸ RingHom.ker_isPrime e
  exact ⟨section_nonempty h0 hs ir.1 dim hf hn,
    section_preconnected e he h0 hs ir dim hf hn⟩

end
end ConjectureE.ConnectedSections
