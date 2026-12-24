import ConjectureE.BrauerGeometry.TraceRationalDomain
import ConjectureE.BrauerGeometry.TraceBoundaryDimension

/-! # Arithmetic purity from vanishing of the first geometric Kummer groups

On an open containing every codimension-one point, restriction on geometric
Kummer cohomology preserves vanishing in degree one and is bijective in
degree two. For Lemma 3.3 this gives pullback of Brauer classes along rational
maps and transfers the vanishing in degree one between birational models.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Symmetric

open Infinitesimal SheafLift BrauerGeometry.Trace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k : Type} [Field k]
open RootTrace Purity TopologicalSpace BrauerGeometry.Trace.Configuration Third Divisor ChowFiniteOrder

theorem restriction_of_first [NumberField k] (j : Y ⟶ X) (p : X ⟶ space k) [IsOpenImmersion j] [Nonempty Y]
    (hp : Variety p) (van : FirstZeros p) (hz : FirstZeros (j ≫ p))
    (h : ∀ l : ℕ, 0 < l → Function.Bijective (rootsPullback (geoMap j p) l 2)) :
    Function.Surjective (brauerPullback j) := by
  haveI := hp.proper p
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  haveI : IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
  haveI : GeometricallyIntegral (j ≫ p) := integral_open j
  intro b
  obtain ⟨n,hn,ht⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (Brauer.torsion b)
  obtain ⟨x,hx⟩ := kummer_lift_of_charZero Y n (j ≫ p) hn b ht
  have he : kummerBrauer Y n hn x = b := Subtype.ext hx
  obtain ⟨a,ha⟩ := (h n hn).2 (geomRestriction (j ≫ p) n x)
  obtain ⟨l,hl,e,w,hw⟩ := Third.invariant_lift p hn (van n hn)
    ⟨a,invariant_of_restriction j p (h n hn).1 x a ha⟩
  have h₀ : geomRestriction (j ≫ p) l (increase e x - rootsPullback j l 2 w) = 0 := by
    change rootsPullback (geometricProjection _) l 2 _ = _
    rw [map_sub,increase_pull,twice,← geoMap_fst,← twice]
    change increase e (geomRestriction (j ≫ p) n x) -
      rootsPullback (geoMap j p) l 2 (geomRestriction p l w) = 0
    rw [← ha,hw,increase_pull,sub_self]
  obtain ⟨c,hc⟩ := arithmetic_kernel _ hl hz (AddMonoidHom.mem_ker.mpr h₀)
  refine ⟨kummerBrauer X l hl (w + rootsPullback p l 2 c),?_⟩
  rw [kummerBrauer_natural,map_add,twice,hc,add_sub_cancel,increase_brauer e hn hl,he]

variable [NumberField k]

theorem large_comparison (p : X ⟶ space k) (hp : Variety p)
    (van : FirstZeros p) (j : Y ⟶ X) [IsOpenImmersion j]
    [Nonempty Y] [AlgebraicGeometry.IsIntegral X]
    (hj : ∀ t : X, CodimOne t → t ∈ Set.range j) :
    FirstZeros (j ≫ p) ∧ ∀ n : ℕ, 0 < n →
      Function.Bijective (rootsPullback (geoMap j p) n 2) := by
  by_cases h : Surjective j
  · haveI := (isIso_iff_isOpenImmersion_and_surjective j).mpr ⟨inferInstance,h⟩
    haveI : IsIso (geoMap j p) := (geoMap_square j p).isIso_fst_of_isIso
    refine ⟨fun n hn => ?_, fun n _ => roots_bijective (geoMap j p) n 2⟩
    haveI := van n hn
    exact (roots_bijective (geoMap j p) n 1).surjective.subsingleton
  haveI := hp.proper p
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  let L := AlgebraicClosure k
  let e := fieldExtensionMap L (K := k)
  haveI : Surjective e := ⟨Function.surjective_to_subsingleton _⟩
  haveI : Flat e := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hs : Variety (geometricStructure p) := ProjectiveSpace.variety_extension p hp e
  haveI := hs.proper _
  haveI := hs.smooth
  haveI : AlgebraicGeometry.IsIntegral (geometricSpace p) := hs.integral _
  haveI : IsNoetherian (geometricSpace p) :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (geometricStructure p)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (geometricStructure p) }
  haveI : Surjective (geometricProjection p) :=
    inferInstanceAs (Surjective (pullback.fst p e))
  haveI : Flat (geometricProjection p) := inferInstanceAs (Flat (pullback.fst p e))
  have sq := geoMap_square j p
  haveI : IsOpenImmersion (geoMap j p) := MorphismProperty.of_isPullback sq.flip inferInstance
  haveI : Surjective (geometricProjection (j ≫ p)) :=
    inferInstanceAs (Surjective (pullback.fst (j ≫ p) e))
  haveI : Nonempty (geometricSpace (j ≫ p)) :=
    ⟨((geometricProjection (j ≫ p)).surjective (Classical.arbitrary Y)).choose⟩
  have hn : ∃ t, t ∉ Set.range (geoMap j p) := by
    by_contra! h'
    apply h
    constructor
    intro x
    obtain ⟨t,rfl⟩ := (geometricProjection p).surjective x
    obtain ⟨y,rfl⟩ := h' t
    exact ⟨geometricProjection (j ≫ p) y,congrArg (fun f => f y) sq.w.symm⟩
  obtain ⟨t,ht⟩ := hn
  obtain ⟨d,hD⟩ := SmoothDimension.global_dimension (geometricStructure p)
  have hd := SmoothDimension.field_dimension (n := d) (geometricStructure p)
  obtain ⟨l,rfl⟩ : ∃ l : ℕ, d = l+1+1 := by
    have le := height_bound j hj sq hd ht
    have he : (0 : ℕ∞) + 1 + 1 ≤ d := (add_le_add_left
      (add_le_add_left (show 0 ≤ Order.height t from bot_le) 1) 1).trans le
    have : 2 ≤ d := by exact_mod_cast he
    exact ⟨d-2, by omega⟩
  have hu := boundary_bound j hj sq hd
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · exact first_large (geometricStructure p) (geoMap j p) hd hu hn (van n hn)
  · exact Purity.kummer_bijective (geometricStructure p) (geoMap j p) hd hu hn

theorem large_domain (p : X ⟶ space k) (hp : Variety p)
    (van : FirstZeros p) (j : S ⟶ X) [IsOpenImmersion j]
    [Nonempty S] (q : Y ⟶ space k) [IsProper q] (f : S ⟶ Y)
    (hf : f ≫ q = j ≫ p) :
    ∃ (D : Scheme.{0}) (d : D ⟶ X) (u : D ⟶ Y) (a : S ⟶ D),
      a ≫ d = j ∧ a ≫ u = f ∧ u ≫ q = d ≫ p ∧
      FirstZeros (d ≫ p) ∧ Function.Surjective (brauerPullback d) := by
  haveI := hp.integral p
  haveI := hp.smooth
  haveI : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from q]
    infer_instance
  let g : X.PartialMap Y := ⟨j.opensRange,j.isOpenEmbedding.isOpen_range.dense
    (Set.range_nonempty j),j.isoOpensRange.inv ≫ f⟩
  have hg : g.hom ≫ q = g.domain.ι ≫ p := by
    change (j.isoOpensRange.inv ≫ f) ≫ q = _
    rw [Category.assoc,hf,← Category.assoc,j.isoOpensRange_inv_comp]
  let r := g.toRationalMap
  haveI : Nonempty r.domain.toScheme := r.dense_domain.nonempty.to_subtype
  obtain ⟨hz, hk⟩ := large_comparison p hp van r.domain.ι (fun x hx => by
    rw [Scheme.Opens.range_ι]
    exact defined_at_divisor p q g hg x hx)
  have H := restriction_of_first r.domain.ι p hp van hz hk
  let a := j.isoOpensRange.hom ≫ X.homOfLE g.le_domain_toRationalMap
  have he : a ≫ r.domain.ι = j := by
    unfold a
    rw [Category.assoc,Scheme.homOfLE_ι]
    exact j.isoOpensRange_hom_ι
  have ha : a ≫ r.toPartialMap.hom = f := by
    have e : X.homOfLE g.le_domain_toRationalMap ≫ r.toPartialMap.hom = g.hom :=
      Scheme.PartialMap.toPartialMap_toRationalMap_restrict g
    unfold a
    rw [Category.assoc,e]
    exact Iso.hom_inv_id_assoc _ _
  refine ⟨_, r.domain.ι, r.toPartialMap.hom, a, he, ha, ?_, hz, H⟩
  haveI : IsOpenImmersion a := by unfold a; infer_instance
  haveI : IsIntegral r.domain.toScheme := isIntegral_of_isOpenImmersion r.domain.ι
  haveI : IsDominant a := ⟨a.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty a)⟩
  apply ext_of_isDominant a
  rw [← Category.assoc, ha, ← Category.assoc, he, hf]

theorem pull_rational (p : X ⟶ space k) (hp : Variety p)
    (van : FirstZeros p) (j : S ⟶ X) [IsOpenImmersion j]
    [Nonempty S] (q : Y ⟶ space k) [IsProper q] (f : S ⟶ Y)
    (hf : f ≫ q = j ≫ p) (b : Brauer.Br Y) :
    ∃ c : Brauer.Br X, brauerPullback j c = brauerPullback f b := by
  obtain ⟨D,d,u,a,he,ha,_,_,H⟩ := large_domain p hp van j q f hf
  obtain ⟨c,hc⟩ := H (brauerPullback u b)
  refine ⟨c,?_⟩
  rw [← he,← ha,brauerPullback_comp a d,
    brauerPullback_comp a u,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,hc]

/-- Vanishing of geometric H¹ passes across a common nonempty open. -/
theorem first_birational (p : X ⟶ space k) (hp : Variety p)
    (van : FirstZeros p) (j : S ⟶ X) [IsOpenImmersion j]
    [Nonempty S] (q : Y ⟶ space k) (hq : Variety q) (f : S ⟶ Y) [IsOpenImmersion f]
    (hf : f ≫ q = j ≫ p) : FirstZeros q := by
  haveI := hq.proper q
  obtain ⟨D,d,u,a,he,ha,hu,hz,_⟩ := large_domain p hp van j q f hf
  have ha' : a ≫ d ≫ p = f ≫ q := by rw [← Category.assoc, he, hf]
  let L := AlgebraicClosure k
  let l := fieldExtensionMap L (K := k)
  haveI : Surjective l := ⟨Function.surjective_to_subsingleton _⟩
  haveI : Surjective (geometricProjection (f ≫ q)) :=
    inferInstanceAs (Surjective (pullback.fst (f ≫ q) l))
  haveI : Nonempty (geometricSpace (f ≫ q)) :=
    ⟨((geometricProjection (f ≫ q)).surjective (Classical.arbitrary S)).choose⟩
  have hY := ProjectiveSpace.variety_extension q hq l
  haveI : AlgebraicGeometry.IsIntegral (geometricSpace q) := hY.integral _
  haveI : Smooth (geometricStructure q) := hY.smooth
  haveI : IsProper (geometricStructure q) := hY.proper _
  haveI : IsOpenImmersion (geoMap f q) := MorphismProperty.of_isPullback
    (geoMap_square f q).flip inferInstance
  let α := ZeroCycle.extendMap L (f ≫ q) (d ≫ p) a ha'
  let β := ZeroCycle.extendMap L (d ≫ p) q u hu
  have eq : α ≫ β = geoMap f q := by
    unfold α β
    rw [ZeroCycle.extendMap_comp]
    subst f
    rfl
  intro n hn
  constructor
  intro x y
  apply Boundary.open_first_injective (geometricStructure q) (geoMap f q) hn
  rw [← eq, rootsPullback_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  exact congrArg (rootsPullback α n 1) ((hz n hn).elim _ _)

end
end ConjectureE.Transfer.Symmetric
