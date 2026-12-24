import ConjectureE.ProjectiveSpace.ProjectiveSimplyConnected
import ConjectureE.SmoothDomain.SmoothIntegral

/-! # Testing finite étale covers on a dense open -/

open TopologicalSpace Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.CoverDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y T P : Scheme.{0}}

variable {k : Type} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field, equality of sheets at pairs of
points in a dense open suffices. Both projections from the complement
of the diagonal are open. -/
theorem iso_of_unique [IrreducibleSpace T] [PreconnectedSpace X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (a : T ⟶ X) [IsFinite a] [Etale a]
    (U : Set T) (hu : IsOpen U) (hne : U.Nonempty)
    (unique : ∀ x y : Spec (.of k) ⟶ T, x ≫ a ≫ p = 𝟙 _ →
      x ≫ a = y ≫ a → Set.range x ⊆ U → Set.range y ⊆ U → x = y) : IsIso a := by
  let d := pullback.diagonal a
  let f := pullback.fst a a
  let g := pullback.snd a a
  haveI : Surjective d := by
    have H : Set.range d = Set.univ := by
      by_contra hn
      have ha := d.isClosedMap.isClosed_range.isOpen_compl
      have hb := Set.nonempty_compl.mpr hn
      have hf := (hu.dense hne).preimage f.isOpenMap
      have hg := (hu.dense hne).preimage g.isOpenMap
      obtain ⟨z,⟨⟨hz,hx⟩,hy⟩,hc⟩ := by
        haveI := LocallyOfFiniteType.jacobsonSpace ((f ≫ a) ≫ p)
        exact nonempty_inter_closedPoints (hg.inter_open_nonempty _
          (ha.inter (hu.preimage f.continuous)) (hf.inter_open_nonempty _ ha hb))
          ((ha.inter (hu.preimage f.continuous)).inter (hu.preimage g.continuous)).isLocallyClosed
      let l := pointOfClosedPoint ((f ≫ a) ≫ p) z hc
      have e : l ≫ f = l ≫ g := by
        apply unique
        · simpa only [Category.assoc] using pointOfClosedPoint_comp ((f ≫ a) ≫ p) z hc
        · rw [Category.assoc,Category.assoc,pullback.condition]
        · rintro _ ⟨t,rfl⟩
          simpa only [Scheme.Hom.comp_apply,l,pointOfClosedPoint_apply] using
            (show f z ∈ U from hx)
        · rintro _ ⟨t,rfl⟩
          simpa only [Scheme.Hom.comp_apply,l,pointOfClosedPoint_apply] using
            (show g z ∈ U from hy)
      have hd : (l ≫ f) ≫ d = l := by
        apply pullback.hom_ext <;> simp only [Category.assoc,d,pullback.diagonal_fst,
          pullback.diagonal_snd,Category.comp_id]
        · rfl
        · exact e
      apply hz
      refine ⟨(l ≫ f) (IsLocalRing.closedPoint k),?_⟩
      change ((l ≫ f) ≫ d) _ = z
      rw [hd]; exact pointOfClosedPoint_apply _ _ _ _
    exact ⟨Set.range_eq_univ.mp H⟩
  haveI := Flat.isIso_of_surjective_of_mono d
  have hfg : f = g := (cancel_epi d).mp
    ((pullback.diagonal_fst a).trans (pullback.diagonal_snd a).symm)
  haveI : Mono a := ⟨fun x y h => by
    exact (pullback.lift_fst x y h).symm.trans
      ((congrArg (fun u => pullback.lift x y h ≫ u) hfg).trans (pullback.lift_snd x y h))⟩
  have hc : IsClopen (Set.range a) := ⟨a.isClosedMap.isClosed_range,a.isOpenMap.isOpen_range⟩
  haveI : Surjective a := ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty a))⟩
  exact Flat.isIso_of_surjective_of_mono a

/-- A nonempty preconnected subset of a smooth variety over an
algebraically closed field lies in a single open and closed component. -/
theorem component (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    (U : Set X) (hu : _root_.IsPreconnected U) (hne : U.Nonempty) :
    ∃ V : X.Opens, U ⊆ Set.range V.ι ∧ ConnectedSpace V.toScheme ∧ IsClosedImmersion V.ι := by
  obtain ⟨x,hx⟩ := hne
  haveI : ∀ x : X, IsDomain (X.presheaf.stalk x) := SmoothDomain.stalk_domain p
  haveI : IsNoetherian X := (AlgebraicGeometry.isNoetherian_iff _).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian p,QuasiCompact.compactSpace_of_compactSpace p⟩
  have H := irreducibleComponent_mem_irreducibleComponents x
  have hc := SmoothDomain.component_clopen H
  let V : X.Opens := ⟨_,hc.2⟩
  refine ⟨V,?_,isConnected_iff_connectedSpace.mp H.1.isConnected,?_⟩
  · rw [Scheme.Opens.range_ι]
    exact hu.subset_isClopen hc ⟨x,hx,mem_irreducibleComponent⟩
  · apply IsClosedImmersion.of_isPreimmersion
    rw [Scheme.Opens.range_ι]
    exact hc.1

theorem equal_on_component (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    (base : TrivialCovers X) (a : T ⟶ X) [IsFinite a] [Etale a]
    (U : Set T) (hu : _root_.IsPreconnected U)
    (x y : Spec (.of k) ⟶ T) (he : x ≫ a = y ≫ a)
    (hx : Set.range x ⊆ U) (hy : Set.range y ⊆ U) : x = y := by
  obtain ⟨V,hV,hc,hi⟩ := component (a ≫ p) U hu ((Set.range_nonempty x).mono hx)
  haveI := base V (V.ι ≫ a) hc inferInstance inferInstance
  let x' := IsOpenImmersion.lift V.ι x (hx.trans hV)
  let y' := IsOpenImmersion.lift V.ι y (hy.trans hV)
  have hx' : x' ≫ V.ι = x := IsOpenImmersion.lift_fac ..
  have hy' : y' ≫ V.ι = y := IsOpenImmersion.lift_fac ..
  have e : x' = y' := by
    apply (cancel_mono (V.ι ≫ a)).mp
    rw [← Category.assoc,← Category.assoc,hx',hy',he]
  rw [← hx',← hy',e]

end
end ConjectureE.CoverDescent
