import ConjectureE.Hypersurface.CutDifferential

/-! # Spreading a smooth projective section over a principal open -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hypersurface
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "G" => projGrading k n
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension

variable {u : Y ⟶ X} {j : X ⟶ Proj (projGrading k n)}
    {p : X ⟶ Spec (.of R)} {F : MvPolynomial (Fin (n+1)) R}

variable {m : ℕ}

/-- A standard smooth chart with homogeneous coordinates normalized
on the entire chart. -/
theorem coordinate_chart (j : X ⟶ Proj G) (p : X ⟶ Spec (.of R))
    [hp : SmoothOfRelativeDimension m p] (x : X) :
    ∃ (A : CommRingCat.{0}) (a : Spec A ⟶ X) (r : R →+* A)
      (c : k →+* A) (v : Fin (n+1) → A) (i : Fin (n+1)) (h : v i = 1),
      IsOpenImmersion a ∧ x ∈ Set.range a ∧ a ≫ p = sp r ∧
        a ≫ j = affinePoint c v i h ∧ r.IsStandardSmoothOfRelativeDimension m := by
  obtain ⟨C,hC⟩ := coordinate_cover j
  obtain ⟨t,z,hz⟩ := C.openCover.exists_eq x
  obtain ⟨c,v,i,h,e⟩ := hC t
  haveI := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension m) hp (C.f t)
  obtain ⟨A,a,r,ha,⟨y,hy⟩,he,hr⟩ := standard_chart (n := m) (C.f t ≫ p) z
  refine ⟨A,a ≫ C.f t,r,(Spec.preimage a).hom.comp c,(Spec.preimage a).hom ∘ v,
    i,by simp [h],inferInstance,⟨y,?_⟩,?_,?_,hr⟩
  · rw [Scheme.Hom.comp_apply,hy]
    exact hz
  · rwa [Category.assoc]
  · rw [Category.assoc,e,affinePoint_natural_morphism]

theorem closed_preimage {E : Type} [Field E] (e : A →+* E) (f : A) :
    f ∈ (sp e (IsLocalRing.closedPoint E)).asIdeal ↔ e f = 0 := by
  change e f ∈ IsLocalRing.maximalIdeal E ↔ e f = 0
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot]

theorem Cut.smooth_along_fibre [IsClosedImmersion u] [SmoothOfRelativeDimension (m+1) p]
    (h : Cut u j p F)
    {K : Type} [Field K] {b : Spec (.of K) ⟶ Spec (.of R)}
    {q : S ⟶ Spec (.of K)} {w : S ⟶ Y} (sq : IsPullback w q (u ≫ p) b)
    [SmoothOfRelativeDimension m q] (y : Y)
    (hy : (u ≫ p) y = b (IsLocalRing.closedPoint K)) : DimAt m (u ≫ p) y := by
  obtain ⟨s,hs,_⟩ := Scheme.exists_preimage_of_isPullback sq y _ hy
  let E := S.residueField s
  let x := S.fromSpecResidueField s
  let t := IsLocalRing.closedPoint E
  have hxy : (x ≫ w) t = y := by
    rw [Scheme.Hom.comp_apply,Scheme.fromSpecResidueField_apply]
    exact hs
  obtain ⟨A,a,r,c,v,i,hi,ha,hz,he,hv,hr⟩ :=
    coordinate_chart (m := m+1) j p (u y)
  have H : Set.range (x ≫ w ≫ u) ⊆ Set.range a := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z t,← Category.assoc,Scheme.Hom.comp_apply,hxy]
    exact hz
  obtain ⟨e,he'⟩ := Infinitesimal.factor_spec a _ H
  have eq := h A a r c v i hi he hv
  obtain ⟨δ,hδ⟩ := fibre_derivative sq eq he' he hr
  have tr : Transverse r (eval₂Hom r v F) (sp e t) :=
    ⟨δ,mt (closed_preimage e _).mp hδ⟩
  apply equation_dimAt he eq tr
  change u y = (Infinitesimal.spec e ≫ a) t
  rw [he',← Category.assoc,Scheme.Hom.comp_apply]
  exact congrArg u hxy.symm

theorem Cut.shrink [IsProper p] [IsClosedImmersion u] [SmoothOfRelativeDimension (m+1) p]
    (h : Cut u j p F)
    {K : Type} [Field K] {b : Spec (.of K) ⟶ Spec (.of R)}
    {q : S ⟶ Spec (.of K)} {w : S ⟶ Y} (sq : IsPullback w q (u ≫ p) b)
    [SmoothOfRelativeDimension m q] :
    ∃ r : R, r ∉ (b (IsLocalRing.closedPoint K)).asIdeal ∧
      ∀ {V T : Scheme.{0}} {l : V ⟶ T} {v : V ⟶ Y} {g : T ⟶ Spec (.of R)},
        IsPullback v l (u ≫ p) g → (∀ t, g t ∈ PrimeSpectrum.basicOpen r) →
        SmoothOfRelativeDimension m l :=
  smooth_shrink (u ≫ p) _ (h.smooth_along_fibre sq)

theorem Cut.integral_pull (h : Cut u j p F) [IsClosedImmersion u] [IsProper p]
    (hj : FibreEmbedding p j) [GeometricallyIntegral p]
    [hp : SmoothOfRelativeDimension (m+1) p] (hm : 1 ≤ m)
    (hF : F.IsHomogeneous d) (hd : 0 < d)
    (t : Spec (.of B) ⟶ Spec (.of R)) [Smooth (pullback.snd (u ≫ p) t)] :
    GeometricallyIntegral (pullback.snd (u ≫ p) t) := by
  let a := overMap u p t
  have he : a ≫ pullback.snd p t = pullback.snd (u ≫ p) t := pullback.lift_snd ..
  have H := h.change_parameters (over_square u p t) (Spec.preimage t).hom
    (q := pullback.snd p t) (by rw [show sp (Spec.preimage t).hom = t from Spec.map_preimage t,pullback.condition])
  haveI := dimension_on_pullback (IsPullback.of_hasPullback p t) hp
  haveI : Smooth (a ≫ pullback.snd p t) := by rw [he]; infer_instance
  rw [← he]
  exact H.integral (hj.pull (.of_hasPullback p t)) (m := m+1) (by omega) (hF.map _) hd

end
end ConjectureE.Hypersurface
