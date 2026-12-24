import ConjectureE.ConnectedSections.CentredNormalization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology

/-! # Vanishing ideals of subsets of projective space -/

open ProjectiveSpectrum
namespace ConjectureE.ConnectedSections
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] {σ : Type} [SetLike σ R] [AddSubgroupClass σ R]
    {G : ℕ → σ} [GradedRing G] {s t : Set (ProjectiveSpectrum G)}

abbrev vertex (G : ℕ → σ) [GradedRing G] := (HomogeneousIdeal.irrelevant G).toIdeal

abbrev van (s : Set (ProjectiveSpectrum G)) := (vanishingIdeal s).toIdeal

theorem van_closed (hs : IsClosed s) : zeroLocus G (van s) = s :=
  (zeroLocus_vanishingIdeal_eq_closure G s).trans hs.closure_eq

theorem van_antitone (h : s ⊆ t) : van t ≤ van s := vanishingIdeal_anti_mono G h

theorem van_prime (hs : IsIrreducible s) : (van s).IsPrime := by
  constructor
  · obtain ⟨x,hx⟩ := hs.1
    exact ne_top_of_le_ne_top x.isPrime.ne_top
      (show van s ≤ x.asHomogeneousIdeal.toIdeal from subset_zeroLocus_vanishingIdeal G s hx)
  intro a b hab
  by_contra! h
  have H (a : R) (ha : a ∉ van s) : (s ∩ (basicOpen G a : Set _)).Nonempty := by
    change a ∉ vanishingIdeal s at ha
    rw [mem_vanishingIdeal] at ha
    push Not at ha
    obtain ⟨x,hx,he⟩ := ha
    exact ⟨x,hx,(mem_basicOpen G _ _).mpr he⟩
  obtain ⟨x,hx,ha,hb⟩ := hs.2 _ _ (isOpen_basicOpen G) (isOpen_basicOpen G)
    (H a h.1) (H b h.2)
  exact (x.isPrime.mem_or_mem ((mem_vanishingIdeal _ _).mp hab x hx)).elim
    ((mem_basicOpen G _ _).mp ha) ((mem_basicOpen G _ _).mp hb)

theorem van_vertex (h0 : ∀ a ∈ G 0, a = 0 ∨ IsUnit a) (hs : s.Nonempty) :
    van s < vertex G := by
  obtain ⟨x,hx⟩ := hs
  have le : van s ≤ x.asHomogeneousIdeal.toIdeal := subset_zeroLocus_vanishingIdeal G s hx
  refine le.trans_lt (lt_of_le_not_ge ?_ x.not_irrelevant_le)
  intro a ha
  apply (HomogeneousIdeal.mem_irrelevant_iff G _).mpr
  rcases h0 _ (DirectSum.decompose G a 0).property with h | h
  · exact h
  · exact (x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (x.asHomogeneousIdeal.2 0 ha) h)).elim

/-- Test radical containment by projective points, accounting for the
irrelevant ideal separately. -/
theorem radical_of_locus {I J : Ideal R} (hI : I.IsHomogeneous G)
    (hv : J ≤ vertex G) (h : zeroLocus G I ⊆ zeroLocus G J) : J ≤ I.radical := by
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro P ⟨le,hp⟩
  by_cases ir : HomogeneousIdeal.irrelevant G ≤ Ideal.homogeneousCore G P
  · exact hv.trans ((Ideal.homogeneousCore.gc G _ _).mpr ir)
  let x : ProjectiveSpectrum G := ⟨Ideal.homogeneousCore G P,hp.homogeneousCore,ir⟩
  have hx : x ∈ zeroLocus G I :=
    (Ideal.homogeneousCore.gc G (⟨I,hI⟩ : HomogeneousIdeal G) P).mp le
  exact (show J ≤ (Ideal.homogeneousCore G P).toIdeal from h hx).trans
    (Ideal.toIdeal_homogeneousCore_le G P)

theorem vertex_of_disjoint (hs : IsClosed s) (ht : IsClosed t) (h : Disjoint s t) :
    vertex G ≤ (van s ⊔ van t).radical := by
  apply radical_of_locus ((vanishingIdeal s).isHomogeneous.sup (vanishingIdeal t).isHomogeneous) le_rfl
  rw [zeroLocus_sup_ideal,van_closed hs,van_closed ht,Set.disjoint_iff_inter_eq_empty.mp h]
  exact Set.empty_subset _

theorem van_lt (hs : IsClosed s) (ht : IsClosed t) (h : s ⊂ t) : van t < van s := by
  refine lt_of_le_of_ne (van_antitone h.1) fun e => h.2 ?_
  exact subset_of_eq ((van_closed ht).symm.trans ((congrArg (fun I : Ideal R =>
    zeroLocus G I) e).trans (van_closed hs)))

open TopologicalSpace in
theorem irreducible_chain {T : Type*} [TopologicalSpace T] {s : Set T}
    (hs : IsClosed s) (dim : 2 ≤ topologicalKrullDim s) :
    ∃ a b c : Set T, IsClosed a ∧ IsClosed b ∧ IsClosed c ∧
      IsIrreducible a ∧ IsIrreducible b ∧ IsIrreducible c ∧ a ⊂ b ∧ b ⊂ c ∧ c ⊆ s := by
  have H := lt_of_lt_of_le (show (1 : WithBot ℕ∞) < 2 by norm_num) dim
  rw [topologicalKrullDim,Order.krullDim_eq_iSup_height,lt_iSup_iff] at H
  obtain ⟨c,hc⟩ := H
  obtain ⟨b,a,hab,hbc⟩ := Order.one_lt_height_iff.mp
    (show 1 < Order.height c from WithBot.coe_lt_coe.mp hc)
  let F (a : IrreducibleCloseds s) := (Subtype.val : s → T) '' (a : Set s)
  have closed (a : IrreducibleCloseds s) : IsClosed (F a) :=
    hs.isClosedEmbedding_subtypeVal.isClosedMap _ a.isClosed
  have irr (a : IrreducibleCloseds s) : IsIrreducible (F a) :=
    a.isIrreducible.image _ continuous_subtype_val.continuousOn
  have lt {a b : IrreducibleCloseds s} (h : a < b) : F a ⊂ F b := by
    refine ⟨Set.image_mono h.le,fun h' => h.not_ge ?_⟩
    exact (Set.image_subset_image_iff Subtype.val_injective).mp h'
  exact ⟨F a,F b,F c,closed a,closed b,closed c,irr a,irr b,irr c,lt hab,lt hbc,
    Set.image_subset_iff.mpr fun x _ => x.property⟩

theorem quotient_strict {I P Q : Ideal R} (h : I ≤ P) (lt : P < Q) :
    P.map (Ideal.Quotient.mk I) < Q.map (Ideal.Quotient.mk I) := by
  refine lt_of_le_of_ne (Ideal.map_mono lt.le) (fun e => lt.ne ?_)
  have H := congrArg (Ideal.comap (Ideal.Quotient.mk I)) e
  rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,Ideal.mk_ker,
    sup_eq_left.mpr h,sup_eq_left.mpr (h.trans lt.le)] at H

theorem vertex_height [Ideal.IsPrime (vertex G)]
    (h0 : ∀ a ∈ G 0, a = 0 ∨ IsUnit a) (hs : IsClosed s)
    (dim : 2 ≤ topologicalKrullDim s) :
    3 ≤ ((vertex G).map (Ideal.Quotient.mk (van s))).height := by
  obtain ⟨a,b,c,ha,hb,hc,ia,ib,ic,ab,bc,cs⟩ := irreducible_chain hs dim
  have A := van_lt ha hb ab
  have B := van_lt hb hc bc
  have C := van_vertex h0 ia.1
  have U := van_antitone cs
  have V := U.trans B.le
  have W := V.trans A.le
  haveI := van_prime ia
  haveI := van_prime ib
  haveI := van_prime ic
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime U
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime V
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime W
  haveI := Ideal.isPrime_map_quotientMk_of_isPrime (W.trans C.le)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (quotient_strict U B)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime (quotient_strict V A)
  have h3 := Ideal.height_add_one_le_of_lt_of_isPrime (quotient_strict W C)
  grw [← h3,← h2,← h1]
  exact le_add_self.trans_eq (by ring)

end
end ConjectureE.ConnectedSections
