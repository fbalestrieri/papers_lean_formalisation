import ConjectureE.CoverDescent.EtaleDiagonal
import ConjectureE.ConnectedSections.GeometricSections
import ConjectureE.Core.NormalizationDescent

/-! # Transport of sheets along a smooth proper fibration -/

open TopologicalSpace Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.CoverDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y T P : Scheme.{0}}

variable {k : Type} [Field k] [IsAlgClosed k]

open ConnectedSections
variable (s : Y ⟶ Spec (.of k)) (f : X ⟶ Y)
    [Smooth f] [IsProper f] (a : T ⟶ X) [IsFinite a] [Etale a]

/-- Two lifts in a preconnected part of the same fibre coincide if the
underlying geometric points coincide and that fibre has trivial covers. -/
theorem equal_in_fibre (b : Spec (.of k) ⟶ Y) (hb : b ≫ s = 𝟙 _)
    (base : TrivialCovers (pullback f b))
    (V : Set T) (hc : _root_.IsPreconnected V)
    (hv : (a ≫ f) '' V ⊆ Set.range b)
    (x y : Spec (.of k) ⟶ T) (e : x ≫ a = y ≫ a) (h : x ≫ a ≫ f = b)
    (hx : Set.range x ⊆ V) (hy : Set.range y ⊆ V) : x = y := by
  let g := a ≫ f
  let i := pullback.fst g b
  let j := overMap a f b
  haveI := isClosedImmersion_of_comp_eq_id s b hb
  haveI : IsFinite j := MorphismProperty.of_isPullback (over_square a f b) (inferInstanceAs (IsFinite a))
  haveI : Etale j := MorphismProperty.of_isPullback (over_square a f b) (inferInstanceAs (Etale a))
  have sub : V ⊆ Set.range i := by
    intro t ht
    obtain ⟨z,hz⟩ := hv ⟨t,ht,rfl⟩
    obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback (.of_hasPullback g b) t z hz.symm
    exact ⟨w,hw⟩
  have hc' : _root_.IsPreconnected (i ⁻¹' V) :=
    i.isClosedEmbedding.isInducing.isPreconnected_image.mp (by
      rw [Set.image_preimage_eq_of_subset sub]; exact hc)
  let u := pullback.lift x (𝟙 _) (show x ≫ g = 𝟙 _ ≫ b from h.trans (Category.id_comp _).symm)
  let v := pullback.lift y (𝟙 _) (show y ≫ g = 𝟙 _ ≫ b by
    rw [show g = a ≫ f from rfl,← Category.assoc,← e,Category.assoc,h,Category.id_comp])
  have hu : u ≫ i = x := pullback.lift_fst ..
  have hw : v ≫ i = y := pullback.lift_fst ..
  have hh : u ≫ j = v ≫ j := by
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,show j ≫ pullback.fst f b = i ≫ a from
        pullback.lift_fst ..,← Category.assoc,← Category.assoc,hu,hw,e]
    · simp [j,overMap,u,v,g]
  have eq := equal_on_component (pullback.snd f b) base j _ hc' u v hh
    (by rintro _ ⟨t,rfl⟩; exact hx ⟨t,congrArg (fun z : Spec (.of k) ⟶ T => z t) hu.symm⟩)
    (by rintro _ ⟨t,rfl⟩; exact hy ⟨t,congrArg (fun z : Spec (.of k) ⟶ T => z t) hw.symm⟩)
  rw [← hu,← hw,eq]

/-- A smooth morphism of integral varieties with a section has a
nonempty open patch with preconnected fibres at all rational points. -/
def OpenFibres (k : Type) [Field k] : Prop :=
  ∀ (D T : Scheme.{0}) (p : T ⟶ Spec (.of k)) (d : D ⟶ T),
    IsIntegral D → IsIntegral T → LocallyOfFiniteType p → Smooth d →
    ∀ z : T ⟶ D, z ≫ d = 𝟙 _ →
    ∃ U : Set D, IsOpen U ∧ U.Nonempty ∧ ∀ t : Spec (.of k) ⟶ T, t ≫ p = 𝟙 _ →
      _root_.IsPreconnected (U ∩ d ⁻¹' Set.range t)

variable [Smooth s] [QuasiCompact s] [GeometricallyIntegral f] [ConnectedSpace T]

theorem transport (spread : OpenFibres k)
    (fibres : ∀ b : Spec (.of k) ⟶ Y, b ≫ s = 𝟙 _ → TrivialCovers (pullback f b)) :
    Transport f a := by
  let g := a ≫ f
  let r := pullback.snd g f
  let h := pullback.fst g f
  let i := pullback.fst r a
  let j := pullback.snd r a
  let w := graph f a
  let z := pullback.lift w (𝟙 _) (show w ≫ r = 𝟙 _ ≫ a from
    (graph_snd f a).trans (Category.id_comp _).symm)
  let p := g ≫ s
  haveI := SmoothDomain.integral p
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨V,hV,hc,hi⟩ := component (i ≫ h ≫ p) (Set.range z)
    (isPreconnected_range z.continuous) (Set.range_nonempty z)
  let m := V.ι ≫ i
  let l := V.ι ≫ j
  let d := m ≫ h
  let u := IsOpenImmersion.lift V.ι z hV
  have hu : u ≫ V.ι = z := IsOpenImmersion.lift_fac ..
  have um : u ≫ m = w := by rw [show m = _ ≫ _ from rfl,← Category.assoc,hu,pullback.lift_fst]
  have ul : u ≫ l = 𝟙 _ := by rw [show l = _ ≫ _ from rfl,← Category.assoc,hu,pullback.lift_snd]
  have ud : u ≫ d = 𝟙 _ := by rw [show d = _ ≫ _ from rfl,← Category.assoc,um,graph_fst]
  haveI := SmoothDomain.integral (d ≫ p)
  obtain ⟨U,op,ne,conn⟩ := spread V T p d inferInstance inferInstance
    inferInstance inferInstance u ud
  have la : l ≫ a = m ≫ r := by
    rw [show l = _ ≫ _ from rfl,show m = _ ≫ _ from rfl,Category.assoc,Category.assoc,
      pullback.condition]
  have lg : l ≫ g = d ≫ g := by
    change l ≫ a ≫ f = (m ≫ h) ≫ g
    rw [← Category.assoc,la,Category.assoc,Category.assoc]
    exact congrArg (m ≫ ·) (pullback.condition (f := g) (g := f)).symm
  haveI : IsIso m := by
    apply iso_of_unique (h ≫ p) m U op ne
    intro x y he eq hx hy
    let t := x ≫ d
    let b := t ≫ g
    have ht : t ≫ p = 𝟙 _ := by simpa only [t,d,Category.assoc] using he
    have hb : b ≫ s = 𝟙 _ := by rw [show b = t ≫ g from rfl,Category.assoc]; exact ht
    let B := U ∩ d ⁻¹' Set.range t
    have vb : g '' (l '' B) ⊆ Set.range b := by
      rintro _ ⟨_,⟨z,⟨_,⟨c,hc⟩⟩,rfl⟩,rfl⟩
      exact ⟨c,by change g (t c) = (l ≫ g) z; rw [hc,lg]; rfl⟩
    have vy : y ≫ d = t := by
      rw [show d = _ ≫ _ from rfl,← Category.assoc,← eq,Category.assoc]
    have same : x ≫ l = y ≫ l := by
      apply equal_in_fibre s f a b hb (fibres b hb) (l '' B)
        ((conn t ht).image _ l.continuous.continuousOn) vb
      · rw [Category.assoc x,Category.assoc y,la,← Category.assoc x,eq,Category.assoc y]
      · change (x ≫ l) ≫ g = _
        rw [Category.assoc,lg,← Category.assoc]
      · rintro _ ⟨z,rfl⟩
        exact ⟨x z,⟨hx ⟨z,rfl⟩,z,rfl⟩,rfl⟩
      · rintro _ ⟨z,rfl⟩
        exact ⟨y z,⟨hy ⟨z,rfl⟩,z,congrArg (fun c : Spec (.of k) ⟶ T => c z) vy.symm⟩,rfl⟩
    apply (cancel_mono V.ι).mp
    apply pullback.hom_ext <;> rw [Category.assoc,Category.assoc]
    · exact eq
    · exact same
  refine ⟨inv m ≫ l,by rw [Category.assoc,la,IsIso.inv_hom_id_assoc],?_⟩
  change w ≫ inv m ≫ l = _
  rw [← um,Category.assoc,IsIso.hom_inv_id_assoc,ul]

theorem fibration_descent
    (spread : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], OpenFibres k) :
    FibrationDescent := by
  intro L _ _ _ X Y s f _ _ _ _ _ _ fibres T a _ _ _
  haveI := SmoothDomain.integral ((a ≫ f) ≫ s)
  haveI := LocallyOfFiniteType.isLocallyNoetherian ((a ≫ f) ≫ s)
  exact descend f a (transport s f a (spread L) fibres)

end
end ConjectureE.CoverDescent
