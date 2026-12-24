import ConjectureE.CoverDescent.SmoothChart
import ConjectureE.CoverDescent.TransportDescent

/-! # Preirreducible patches in fibres over rational points -/

open TopologicalSpace Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.CoverDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y T P : Scheme.{0}}

variable {R A : Type} [CommRing R] [CommRing A]

variable {k K : Type} [Field k] [Field K]

abbrev ringMap {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) :=
  Spec.map (CommRingCat.ofHom f)

def centre (x : A →+* K) : Spec (.of A) := ⟨RingHom.ker x,RingHom.ker_isPrime x⟩

theorem centre_apply (x : A →+* K) :
    ringMap x (IsLocalRing.closedPoint K) = centre x := by
  apply PrimeSpectrum.ext
  change Ideal.comap x (IsLocalRing.maximalIdeal K) = RingHom.ker x
  rw [IsLocalRing.maximalIdeal_eq_bot,RingHom.ker_eq_comap_bot]

theorem centre_specializes (q : A →+* K) (x : A →+* k) (h : RingHom.ker q ≤ RingHom.ker x) :
    centre q ⤳ centre x := (PrimeSpectrum.le_iff_specializes _ _).mp h

variable [IsAlgClosed k]
variable (p : T ⟶ Spec (.of k)) (d : X ⟶ T) [LocallyOfFiniteType p] [Smooth d]

theorem rational_lift (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (t : Spec (.of k) ⟶ T) (ht : t ≫ p = 𝟙 _)
    (U : Set X) (hu : IsOpen U) (hj : U ⊆ Set.range j)
    (V : Set X) (hv : IsOpen V) (hne : ((U ∩ d ⁻¹' Set.range t) ∩ V).Nonempty) :
    ∃ x : A →+* k, j (centre x) ∈ U ∩ V ∧ ringMap x ≫ j ≫ d = t := by
  haveI := isClosedImmersion_of_comp_eq_id p t ht
  haveI := LocallyOfFiniteType.jacobsonSpace (d ≫ p)
  obtain ⟨z,⟨⟨zu,zt⟩,zv⟩,hz⟩ := nonempty_inter_closedPoints hne
    ((hu.isLocallyClosed.inter (t.isClosedMap.isClosed_range.isLocallyClosed.preimage
      d.continuous)).inter hv.isLocallyClosed)
  let a := pointOfClosedPoint (d ≫ p) z hz
  have ha (l) : a l = z := pointOfClosedPoint_apply _ _ _ l
  obtain ⟨x,hx⟩ := affine_lift a j (by rw [ha]; exact hj zu)
  refine ⟨x,?_,?_⟩
  · rw [← centre_apply,← Scheme.Hom.comp_apply,hx,ha]
    exact ⟨zu,zv⟩
  rw [← Category.assoc,hx]
  obtain ⟨b,hb⟩ := Disc.lift_field t (a ≫ d) (by rw [Scheme.Hom.comp_apply,ha]; exact zt)
  have he : b = 𝟙 _ := by
    rw [← Category.comp_id b,← ht,← Category.assoc,hb,Category.assoc]
    exact (pointOfClosedPoint_comp (d ≫ p) z hz).trans ht.symm
  rw [← hb,he,Category.id_comp]

/-- Pass from the common generization property on an affine chart to
preirreducibility on an open subset of the original scheme. -/
theorem patch [IsDomain R] [IsDomain A]
    (m : Spec (.of R) ⟶ T) [IsOpenImmersion m]
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (i : R →+* A) (hi : i.Smooth) (e : j ≫ d = ringMap i ≫ m)
    {n : ℕ} (D : Chart (Option (Fin n)) i) (o : A →+* FractionRing R)
    (ho : o.comp i = algebraMap R _) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ t : Spec (.of k) ⟶ T, t ≫ p = 𝟙 _ →
      _root_.IsPreconnected (U ∩ d ⁻¹' Set.range t) := by
  obtain ⟨c,hc,H⟩ := D.fibre_point hi o ho k
  let W : Set (Spec (.of A)) := (PrimeSpectrum.basicOpen (i c)).carrier
  let U := j '' W
  have hu : IsOpen U := j.isOpenMap W (PrimeSpectrum.basicOpen (i c)).isOpen
  have hj : U ⊆ Set.range j := Set.image_subset_range _ _
  refine ⟨U,hu,⟨j (centre o),centre o,?_,rfl⟩,fun t ht => ?_⟩
  · change o.comp i c ≠ 0
    rw [ho]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hc
  apply IsPreirreducible.isPreconnected
  intro u v opu opv nu nv
  obtain ⟨x,⟨xu,hx⟩,xt⟩ := rational_lift p d j t ht U hu hj u opu nu
  obtain ⟨y,⟨_,hy⟩,yt⟩ := rational_lift p d j t ht U hu hj v opv nv
  have eq (z : A →+* k) (hz : ringMap z ≫ j ≫ d = t) :
      ringMap (z.comp i) ≫ m = t := by
    rw [e,← Category.assoc] at hz
    dsimp only [ringMap] at hz
    rw [← Spec.map_comp] at hz
    exact hz
  have same : y.comp i = x.comp i := by
    have H' := (cancel_mono m).mp ((eq y yt).trans (eq x xt).symm)
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective H')
  have nc : (x.comp i) c ≠ 0 := by
    obtain ⟨a,ha,h⟩ := xu
    rw [j.isOpenEmbedding.injective h] at ha
    exact ha
  obtain ⟨E,_,q,hq,h₁,h₂⟩ := H (x.comp i) nc x y rfl same
  have ux := (centre_specializes q x h₁).map j.continuous
  have vy := (centre_specializes q y h₂).map j.continuous
  refine ⟨j (centre q),⟨ux.mem_open hu xu,?_⟩,ux.mem_open opu hx,vy.mem_open opv hy⟩
  have hqx : ringMap i (centre q) = ringMap i (centre x) := PrimeSpectrum.ext hq
  refine ⟨IsLocalRing.closedPoint k,?_⟩
  change _ = (j ≫ d) (centre q)
  rw [e,Scheme.Hom.comp_apply,hqx,← Scheme.Hom.comp_apply,← e]
  exact ((congrArg (fun l : Spec (.of k) ⟶ T => l (IsLocalRing.closedPoint k)) xt).symm.trans
    (congrArg (j ≫ d) (centre_apply x)))

/-- An open patch with preconnected rational fibres exists in every
smooth family of integral varieties with a section. -/
theorem open_fibres (k : Type) [Field k] [IsAlgClosed k] : OpenFibres k := by
  intro X T p d _ _ _ _ z hz
  obtain ⟨R,m,hm,x,_⟩ := Scheme.exists_Spec_apply_eq (Classical.arbitrary T)
  haveI : Nonempty (Spec R) := ⟨x⟩
  haveI : IsDomain R := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion m)
  let a := pullback.fst d m
  let b := pullback.snd d m
  let s := pullback.lift (m ≫ z) (𝟙 _) (show (m ≫ z) ≫ d = 𝟙 _ ≫ m by
    rw [Category.assoc,hz,Category.comp_id,Category.id_comp])
  haveI : Nonempty ↥(pullback d m) := ⟨s x⟩
  haveI := isIntegral_of_isOpenImmersion a
  obtain ⟨A,j,i,n,_,hj,e,hi,⟨D⟩,o,ho⟩ := chart_with_section b s (pullback.lift_snd ..)
  apply patch p d m (j ≫ a) i hi _ D o ho
  rw [Category.assoc,show a ≫ d = b ≫ m from pullback.condition,← Category.assoc,e]

/-- Finite étale covers descend along smooth proper geometrically
integral fibrations whose closed fibres are simply connected. -/
theorem descent : FibrationDescent :=
  fibration_descent fun k _ _ _ => open_fibres k

end
end ConjectureE.CoverDescent
