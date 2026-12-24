import ConjectureE.GeometricCohomology.RatioTest

/-! # The incidence family is an open graph off the common curve -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "G" => projGrading k n
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {g : MvPolynomial (Fin (n+1)) k}

theorem Ratios.square [Mono u] (H : Ratios u j g F)
    {x : Spec (.of A) ⟶ X}
    {c : k →+* A} {v : Fin (n+1) → A} {l : Fin (n+1)} {h : v l = 1}
    (hc : x ≫ j = affinePoint c v l h)
    (hx : x ≫ p = sp c) (hg : IsUnit (eval₂Hom c v g)) :
    ∃ a : Spec (.of A) ⟶ Z, IsPullback a (𝟙 _) (ambient u) x := by
  obtain ⟨a,ha⟩ := H.lift x hc hx hg
  refine ⟨a,IsPullback.mk' (ha.trans (Category.id_comp _).symm)
    (fun _ _ _ _ h' => (cancel_mono (𝟙 _)).mp h') ?_⟩
  intro T y b e
  refine ⟨b,?_,Category.comp_id _⟩
  apply T.affineOpenCover.openCover.hom_ext
  intro t
  let z := T.affineOpenCover.f t
  obtain ⟨r,hr⟩ := sp_surjective (z ≫ b)
  have he : (z ≫ b ≫ a) ≫ ambient u = (z ≫ y) ≫ ambient u := by
    simp only [Category.assoc,ha,e]
  change z ≫ b ≫ a = z ≫ y
  refine H.unique he (c := r.comp c) (v := r ∘ v) (l := l)
    (h := by rw [Function.comp_apply,h,map_one]) ?_ ?_ ?_
  · rw [Category.assoc,Category.assoc,← Category.assoc a,ha,← Category.assoc,← hr,hc,
      sp,affinePoint_natural]
  · rw [Category.assoc,Category.assoc,← Category.assoc a,ha,← Category.assoc,← hr,hx,sp_comp]
  · rw [← Hypersurface.eval_comp]
    exact hg.map r

theorem Ratios.open_chart [Mono u] (H : Ratios u j g F)
    (hj : j ≫ projectiveStructure k n = p) (hd : 0 < d) (hg : g.IsHomogeneous d)
    {x : X} (hx : x ∉ locus j g) :
    ∃ (V : Scheme.{0}) (i : V ⟶ X) (a : V ⟶ Z), IsOpenImmersion i ∧ x ∈ Set.range i ∧
      IsPullback a (𝟙 _) (ambient u) i := by
  obtain ⟨U,hU⟩ := coordinate_cover j
  obtain ⟨s,z,rfl⟩ := U.openCover.exists_eq x
  obtain ⟨c,v,l,h,hc⟩ := hU s
  let f := eval₂Hom c v g
  let B := Localization.Away f
  let r := algebraMap (U.X s) B
  haveI : IsOpenImmersion (sp r) := IsOpenImmersion.of_isLocalization f
  have hz : z ∈ Set.range (sp r) := by
    change z ∈ Set.range (PrimeSpectrum.comap (algebraMap (U.X s) (Localization.Away f)))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
    have hn : z ∈ (U.f s ≫ j) ⁻¹ᵁ Proj.basicOpen G g := not_not.mp
      (mt (mem_locus _ _).mpr hx)
    rw [hc,affinePoint_homogeneous c v l h hd hg] at hn
    exact hn
  obtain ⟨a,hs⟩ := H.square (x := sp r ≫ U.f s) (c := r.comp c) (v := r ∘ v) (l := l)
    (h := by rw [Function.comp_apply,h,map_one]) (by rw [Category.assoc,hc,sp,affinePoint_natural])
    (by rw [← hj,← Category.assoc,Category.assoc (sp r),hc,sp,affinePoint_natural,
      affinePoint_over])
    (by rw [← Hypersurface.eval_comp]; exact IsLocalization.Away.algebraMap_isUnit f)
  obtain ⟨b,hb⟩ := hz
  exact ⟨_,_,a,inferInstance,⟨b,congrArg (U.f s) hb⟩,hs⟩

theorem Ratios.open_at [Mono u] (H : Ratios u j g F)
    (hj : j ≫ projectiveStructure k n = p) (hd : 0 < d) (hg : g.IsHomogeneous d)
    {z : Z} (hz : ambient u z ∉ locus j g) :
    ∃ (V : Scheme.{0}) (a : V ⟶ Z), IsOpenImmersion a ∧ z ∈ Set.range a ∧
      IsOpenImmersion (a ≫ ambient u) := by
  obtain ⟨V,i,a,hi,⟨t,ht⟩,sq⟩ := H.open_chart hj hd hg hz
  obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback sq z t ht.symm
  haveI : IsOpenImmersion a := MorphismProperty.of_isPullback sq.flip hi
  exact ⟨V,a,inferInstance,⟨_,hw⟩,by rw [sq.w,Category.id_comp]; exact hi⟩

end
end ConjectureE.GeometricCohomology
