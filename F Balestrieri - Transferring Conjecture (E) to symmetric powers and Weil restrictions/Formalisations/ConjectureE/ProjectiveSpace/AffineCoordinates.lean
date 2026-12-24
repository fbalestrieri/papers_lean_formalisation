import ConjectureE.Core.ProjectiveVariety

/-! # Projective coordinates on affine schemes -/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.AuxiliaryProduct HomogeneousLocalization
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k A B : Type} [Field k] [CommRing A] [CommRing B] {n : ℕ}

local notation "P" => MvPolynomial (Fin (n+1)) k
local notation "G" => projGrading k n

theorem eval_scaled (c : k →+* A) (v w : Fin (n+1) → A) (a : A)
    (h : ∀ i, w i = a * v i) {d : ℕ} {t : P} (ht : t ∈ G d) :
    MvPolynomial.eval₂Hom c w t = a ^ d * MvPolynomial.eval₂Hom c v t := by
  change MvPolynomial.eval₂ c w t = a ^ d * MvPolynomial.eval₂ c v t
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := MvPolynomial.IsHomogeneous.degree_eq_sum_deg_support ht hs
  simp only [h, mul_pow, Finset.prod_mul_distrib, hd, Finset.prod_pow_eq_pow_sum]
  ac_rfl

/-- Apply an evaluation to degree-zero fractions on a principal affine chart. -/
def fractionEval (f : P →+* A) {t : P} (ht : IsUnit (f t)) :
    Away G t →+* A :=
  (Localization.awayLift f t ht).comp (algebraMap _ (Localization.Away t))

variable {f g : MvPolynomial (Fin (n+1)) k →+* A} {t : MvPolynomial (Fin (n+1)) k}

theorem fractionEval_spec (ht : IsUnit (f t)) (x : NumDenSameDeg G (.powers t)) :
    fractionEval f ht (mk x) * f x.den.val = f x.num.val := by
  rw [fractionEval, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, val_mk, Localization.mk_eq_mk']
  have aux := congrArg (Localization.awayLift f t ht)
    (IsLocalization.mk'_spec (Localization.Away t) x.num.val ⟨x.den.val,x.den_mem⟩)
  simpa only [map_mul, Localization.awayLift, IsLocalization.Away.lift_eq] using aux

theorem fractionEval_natural (ht : IsUnit (f t)) (r : A →+* B) :
    r.comp (fractionEval f ht) = fractionEval (r.comp f) (ht.map r) := by
  rw [fractionEval, fractionEval, ← RingHom.comp_assoc]
  congr 1
  apply IsLocalization.ringHom_ext (.powers t)
  apply RingHom.ext
  intro u
  simp only [RingHom.comp_apply, Localization.awayLift, IsLocalization.Away.lift_eq]

theorem fractionEval_scaled (c : k →+* A) (v w : Fin (n+1) → A) (a : A)
    (h : ∀ i, w i = a * v i) (hv : IsUnit (MvPolynomial.eval₂Hom c v t))
    (hw : IsUnit (MvPolynomial.eval₂Hom c w t)) :
    fractionEval (MvPolynomial.eval₂Hom c v) hv =
      fractionEval (MvPolynomial.eval₂Hom c w) hw := by
  apply RingHom.ext
  intro x
  obtain ⟨y,rfl⟩ := mk_surjective x
  have hy : IsUnit (MvPolynomial.eval₂Hom c w y.den.val) := by
    obtain ⟨i,hi⟩ := y.den_mem
    rw [← hi, map_pow]
    exact hw.pow _
  apply hy.mul_right_cancel
  rw [fractionEval_spec hw, eval_scaled c v w a h y.den.property,
    eval_scaled c v w a h y.num.property, mul_left_comm, fractionEval_spec hv]

theorem fractionEval_awayMap {s u : P} {d : ℕ} (ht : IsUnit (f t))
    (hu : IsUnit (f u)) (hs : s ∈ G d) (he : u = t * s) :
    (fractionEval f hu).comp (awayMap G hs he) = fractionEval f ht := by
  apply RingHom.ext
  intro x
  simp only [fractionEval, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, val_awayMap]
  rw [← RingHom.comp_apply]
  congr 1
  apply IsLocalization.ringHom_ext (.powers t)
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, Localization.awayLift, IsLocalization.Away.lift_eq]

local notation "Xv" j:arg => MvPolynomial.X (R := k) j

def onChart (f : P →+* A) (i : Fin (n+1)) (h : IsUnit (f (Xv i))) :
    Spec (.of A) ⟶ Proj G :=
  Spec.map (CommRingCat.ofHom (fractionEval f h)) ≫
    Proj.awayι _ (Xv i) (MvPolynomial.isHomogeneous_X _ _) Nat.zero_lt_one

theorem onChart_natural (i : Fin (n+1)) (h : IsUnit (f (Xv i))) (r : A →+* B) :
    Spec.map (CommRingCat.ofHom r) ≫ onChart f i h = onChart (r.comp f) i (h.map r) := by
  rw [onChart, onChart, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  simp only [fractionEval_natural]

theorem onChart_product (i j : Fin (n+1)) (hi : IsUnit (f (Xv i))) {u : P}
    (hu : IsUnit (f u)) (e : u = Xv i * Xv j) :
    onChart f i hi = Spec.map (CommRingCat.ofHom (fractionEval f hu)) ≫
      Proj.awayι G u (e ▸ SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X k i)
        (MvPolynomial.isHomogeneous_X k j)) (by decide : 0 < 1+1) := by
  rw [← Proj.SpecMap_awayMap_awayι G (MvPolynomial.isHomogeneous_X k i) Nat.zero_lt_one
    (MvPolynomial.isHomogeneous_X k j) e, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  simp only [fractionEval_awayMap hi, onChart]

theorem onChart_eq (i j : Fin (n+1)) (hi : IsUnit (f (Xv i))) (hj : IsUnit (f (Xv j))) :
    onChart f i hi = onChart f j hj := by
  have hu : IsUnit (f (Xv i * Xv j)) := by rw [map_mul]; exact hi.mul hj
  rw [onChart_product i j hi hu rfl, onChart_product j i hj hu (mul_comm _ _)]

theorem onChart_scaled (c : k →+* A) (v w : Fin (n+1) → A) (a : A)
    (h : ∀ i, w i = a * v i) (i j : Fin (n+1))
    (hv : IsUnit (MvPolynomial.eval₂Hom c v (Xv i)))
    (hw : IsUnit (MvPolynomial.eval₂Hom c w (Xv j))) :
    onChart (MvPolynomial.eval₂Hom c v) i hv =
      onChart (MvPolynomial.eval₂Hom c w) j hw := by
  have hvj : IsUnit (MvPolynomial.eval₂Hom c v (Xv j)) := by
    rw [MvPolynomial.eval₂Hom_X', h, IsUnit.mul_iff] at hw
    rw [MvPolynomial.eval₂Hom_X']
    exact hw.2
  rw [onChart_eq i j hv hvj, onChart, onChart, fractionEval_scaled c v w a h hvj hw]

theorem fractionEval_ratio (i j : Fin (n+1)) (hi : f (Xv i) = 1) (hu : IsUnit (f (Xv i))) :
    fractionEval f hu (Away.isLocalizationElem (𝒜 := G)
      (MvPolynomial.isHomogeneous_X k i) (MvPolynomial.isHomogeneous_X k j)) = f (Xv j) := by
  simp only [fractionEval, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.isLocalizationElem, Away.val_mk]
  rw [Localization.awayLift_mk f _ _ 1 (by rw [hi, one_mul])]
  simp

theorem onChart_preimage (i j : Fin (n+1)) (hi : f (Xv i) = 1) (hu : IsUnit (f (Xv i))) :
    onChart f i hu ⁻¹ᵁ Proj.basicOpen G (Xv j) = PrimeSpectrum.basicOpen (f (Xv j)) := by
  rw [onChart, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen G
    (MvPolynomial.isHomogeneous_X k i) Nat.zero_lt_one (MvPolynomial.isHomogeneous_X k j)
    Nat.zero_lt_one, ← fractionEval_ratio i j hi hu]
  rfl

def affinePoint (c : k →+* A) (v : Fin (n+1) → A) (i : Fin (n+1)) (h : v i = 1) :
    Spec (.of A) ⟶ Proj G :=
  onChart (MvPolynomial.eval₂Hom c v) i (by rw [MvPolynomial.eval₂Hom_X', h]; exact isUnit_one)

theorem affinePoint_preimage (c : k →+* A) (v : Fin (n+1) → A) (i j : Fin (n+1))
    (h : v i = 1) :
    affinePoint c v i h ⁻¹ᵁ Proj.basicOpen G (Xv j) = PrimeSpectrum.basicOpen (v j) := by
  rw [affinePoint, onChart_preimage i j (by rw [MvPolynomial.eval₂Hom_X', h]),
    MvPolynomial.eval₂Hom_X']

theorem affinePoint_natural (c : k →+* A) (v : Fin (n+1) → A) (i : Fin (n+1))
    (h : v i = 1) (r : A →+* B) :
    Spec.map (CommRingCat.ofHom r) ≫ affinePoint c v i h =
      affinePoint (r.comp c) (r ∘ v) i (by simp [h]) := by
  have he : r.comp (MvPolynomial.eval₂Hom c v) = MvPolynomial.eval₂Hom (r.comp c) (r ∘ v) :=
    MvPolynomial.ringHom_ext (by simp) (by simp)
  simp only [affinePoint, onChart_natural, he]

def chartConstants (k : Type) [Field k] {n : ℕ} (i : Fin (n+1)) :
    k →+* Away (projGrading k n) (MvPolynomial.X i) :=
  (fromZeroRingHom _ _).comp (constantMap k n)

theorem fractionEval_constants (c : k →+* A) (v : Fin (n+1) → A) (i : Fin (n+1))
    (h : IsUnit (MvPolynomial.eval₂Hom c v (Xv i))) :
    (fractionEval (MvPolynomial.eval₂Hom c v) h).comp (chartConstants k i) = c := by
  apply RingHom.ext
  intro r
  simp only [fractionEval, chartConstants, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, fromZeroRingHom,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, val_mk]
  change Localization.awayLift _ (Xv i) h (Localization.mk (MvPolynomial.C r) 1) = c r
  rw [Localization.mk_one_eq_algebraMap, Localization.awayLift,
    IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_C]

theorem affinePoint_over (c : k →+* A) (v : Fin (n+1) → A) (i : Fin (n+1)) (h : v i = 1) :
    affinePoint c v i h ≫ projectiveStructure k n = Spec.map (CommRingCat.ofHom c) := by
  rw [affinePoint, onChart, projectiveStructure, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun r : k →+* A => Spec.map (CommRingCat.ofHom r))
    (fractionEval_constants c v i (by rw [MvPolynomial.eval₂Hom_X', h]; exact isUnit_one))

theorem fractionEval_surjective (c : k →+* A) (v : Fin (n+1) → A) (i : Fin (n+1))
    (h : v i = 1) (hu : IsUnit (MvPolynomial.eval₂Hom c v (Xv i)))
    (hs : Function.Surjective (MvPolynomial.eval₂Hom c v)) :
    Function.Surjective (fractionEval (MvPolynomial.eval₂Hom c v) hu) := by
  let u := MvPolynomial.eval₂Hom (chartConstants k i) (fun j : Fin (n+1) =>
    Away.isLocalizationElem (𝒜 := G) (MvPolynomial.isHomogeneous_X k i)
      (MvPolynomial.isHomogeneous_X k j))
  have he : (fractionEval (MvPolynomial.eval₂Hom c v) hu).comp u =
      MvPolynomial.eval₂Hom c v := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · dsimp only [u]
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      exact DFunLike.congr_fun (fractionEval_constants c v i hu) r
    · dsimp only [u]
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
        fractionEval_ratio i j (by rw [MvPolynomial.eval₂Hom_X', h])]
  intro a
  obtain ⟨t,rfl⟩ := hs a
  exact ⟨u t, DFunLike.congr_fun he t⟩

theorem affinePoint_scaled (c : k →+* A) (v w : Fin (n+1) → A) (a : A)
    (h : ∀ i, w i = a * v i) (i j : Fin (n+1)) (hi : v i = 1) (hj : w j = 1) :
    affinePoint c v i hi = affinePoint c w j hj :=
  onChart_scaled c v w a h i j _ _

/-- If the normalized coordinates generate, the map to the standard chart
is a closed immersion. -/
theorem affinePoint_factor (c : k →+* A) (v : Fin (n+1) → A) (i : Fin (n+1))
    (h : v i = 1) (hs : Function.Surjective (MvPolynomial.eval₂Hom c v)) :
    ∃ r : Spec (.of A) ⟶ (Proj.basicOpen G (Xv i)).toScheme,
      IsClosedImmersion r ∧ r ≫ (Proj.basicOpen G (Xv i)).ι = affinePoint c v i h := by
  have hu : IsUnit (MvPolynomial.eval₂Hom c v (Xv i)) := by
    rw [MvPolynomial.eval₂Hom_X', h]
    exact isUnit_one
  let e := Proj.basicOpenIsoSpec G (Xv i) (MvPolynomial.isHomogeneous_X k i) Nat.zero_lt_one
  let r := CommRingCat.ofHom (fractionEval (MvPolynomial.eval₂Hom c v) hu)
  haveI := IsClosedImmersion.spec_of_surjective r (fractionEval_surjective c v i h hu hs)
  exact ⟨Spec.map r ≫ e.inv, inferInstance, Category.assoc _ _ _⟩

end
end ConjectureE.ProjectiveSpace
