import ConjectureE.ProjectiveSpace.FiniteProjective

/-! # Transporting projective coordinates between ground fields

For schemes with two ground field maps the same homogeneous coordinates
define a point of either projective space. Compare on arbitrary affine
tests, even when the testing ring has nilpotents.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K A B : Type} [Field k] [Field K] [CommRing A] [CommRing B]
    {X Y : Scheme.{0}} {n : ℕ}

theorem affinePoint_injective {c : k →+* A} {d : k →+* A}
    {v w : Fin (n+1) → A} {i : Fin (n+1)} {hi : v i = 1} {hj : w i = 1}
    (h : affinePoint c v i hi = affinePoint d w i hj) : v = w := by
  let f := MvPolynomial.eval₂Hom c v
  let g := MvPolynomial.eval₂Hom d w
  have hf : f (MvPolynomial.X i) = 1 := by simp [f, hi]
  have hg : g (MvPolynomial.X i) = 1 := by simp [g, hj]
  have he : fractionEval f (isUnit_iff_exists_inv.mpr ⟨1,by rw [hf,mul_one]⟩) =
      fractionEval g (isUnit_iff_exists_inv.mpr ⟨1,by rw [hg,mul_one]⟩) := by
    apply_fun fun r => Spec.map (CommRingCat.ofHom r) using
      (fun r s h => congrArg CommRingCat.Hom.hom (Spec.map_injective h))
    rw [← cancel_mono (chartMap k i)]
    exact h
  funext t
  have ht := DFunLike.congr_fun he (coordinate k i t)
  rw [coordinate, fractionEval_ratio i t hf, fractionEval_ratio i t hg] at ht
  simpa [f,g] using ht

theorem affinePoint_scale {c d : k →+* A}
    {v w : Fin (n+1) → A} {i j : Fin (n+1)} {hi : v i = 1} {hj : w j = 1}
    (h : affinePoint c v i hi = affinePoint d w j hj) :
    ∀ t, w t = w i * v t := by
  have hu : IsUnit (w i) := by
    have e : PrimeSpectrum.basicOpen (w i) = ⊤ := by
      rw [← affinePoint_preimage d w j i hj, ← h, affinePoint_preimage, hi,
        PrimeSpectrum.basicOpen_one]
    by_contra hn
    obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal (Ideal.span {w i})
      (fun h => hn (Ideal.span_singleton_eq_top.mp h))
    have hx : (⟨m,hm.isPrime⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen (w i) := by
      rw [e]; trivial
    exact hx (hle (Ideal.subset_span rfl))
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
  let u := fun t => b * w t
  have hi' : u i = 1 := (mul_comm _ _).trans hb
  have vu : v = u := affinePoint_injective
    (h.trans (affinePoint_scaled d w u b (fun _ => rfl) j i hj hi'))
  intro t
  rw [vu]
  simp only [u, ← mul_assoc, hb, one_mul]

theorem change_coordinates {c d : k →+* A}
    {v w : Fin (n+1) → A} {i j : Fin (n+1)} {hi : v i = 1} {hj : w j = 1}
    (h : affinePoint c v i hi = affinePoint d w j hj) (r : K →+* A) :
    affinePoint r v i hi = affinePoint r w j hj :=
  affinePoint_scaled r v w (w i) (affinePoint_scale h) i j hi hj

/-- An arbitrary morphism admits normalized coordinates locally. -/
theorem coordinate_cover (p : X ⟶ Proj (projGrading k n)) :
    ∃ C : Scheme.AffineOpenCover.{0} X, ∀ i, ∃ (c : k →+* C.X i) (v : Fin (n+1) → C.X i)
      (j : Fin (n+1)) (h : v j = 1), C.f i ≫ p = affinePoint c v j h := by
  let D : X.OpenCover := (standardCover k n).pullback₁ p
  refine ⟨D.affineRefinement, ?_⟩
  rintro ⟨i,e⟩
  let u := (D.X i).affineCover.f e
  let r := Spec.preimage (u ≫ (standardCover k n).pullbackHom p i)
  refine ⟨r.hom.comp (chartConstants k i), r.hom ∘ coordinate k i, i,
    by simp [coordinate_self], ?_⟩
  rw [← affinePoint_natural (chartConstants k i) (coordinate k i) i (coordinate_self i) r.hom,
    universal_coordinate]
  change (u ≫ D.f i) ≫ p = Spec.map r ≫ (standardCover k n).f i
  rw [Spec.map_preimage, Category.assoc, Category.assoc, Scheme.Cover.pullbackHom_map]

theorem affinePoint_natural_morphism (c : k →+* A) (v : Fin (n+1) → A) (i : Fin (n+1))
    (h : v i = 1) (r : Spec (.of B) ⟶ Spec (.of A)) :
    r ≫ affinePoint c v i h =
      affinePoint ((Spec.preimage r).hom.comp c) ((Spec.preimage r).hom ∘ v) i (by simp [h]) := by
  rw [← affinePoint_natural c v i h (Spec.preimage r).hom]
  exact congrArg (· ≫ affinePoint c v i h) (Spec.map_preimage r).symm

theorem affinePoint_transfer {c : k →+* A} {d : k →+* B}
    {v : Fin (n+1) → A} {w : Fin (n+1) → B}
    {i j : Fin (n+1)} {hi : v i = 1} {hj : w j = 1}
    {r : K →+* A} {s : K →+* B}
    (a : X ⟶ Spec (.of A)) (b : X ⟶ Spec (.of B))
    (h : a ≫ affinePoint c v i hi = b ≫ affinePoint d w j hj)
    (e : a ≫ Spec.map (CommRingCat.ofHom r) = b ≫ Spec.map (CommRingCat.ofHom s)) :
    a ≫ affinePoint r v i hi = b ≫ affinePoint s w j hj := by
  apply X.affineCover.hom_ext
  intro t
  let u := X.affineCover.f t
  have he := congrArg (fun m => u ≫ m) e
  dsimp only at he
  rw [← Category.assoc, ← Category.assoc] at he
  have eq := congrArg (fun m => (Spec.preimage m).hom) he
  simp only [Spec.preimage_comp,Spec.preimage_map,CommRingCat.hom_comp,CommRingCat.hom_ofHom] at eq
  have hh := congrArg (fun m => u ≫ m) h
  dsimp only at hh
  rw [← Category.assoc,← Category.assoc,affinePoint_natural_morphism,
    affinePoint_natural_morphism] at hh
  change u ≫ _ = u ≫ _
  rw [← Category.assoc,← Category.assoc,affinePoint_natural_morphism,
    affinePoint_natural_morphism,eq]
  exact change_coordinates hh _

def Matches (p : X ⟶ Proj (projGrading k n)) (q : X ⟶ Spec (.of K))
    (u : X ⟶ Proj (projGrading K n)) : Prop :=
  ∀ (A : Type) [CommRing A] (x : Spec (.of A) ⟶ X) (c : k →+* A) (d : K →+* A)
    (v : Fin (n+1) → A) (i : Fin (n+1)) (h : v i = 1),
    x ≫ p = affinePoint c v i h → x ≫ q = Spec.map (CommRingCat.ofHom d) →
      x ≫ u = affinePoint d v i h

theorem transport_coordinates (p : X ⟶ Proj (projGrading k n)) (q : X ⟶ Spec (.of K)) :
    ∃ u : X ⟶ Proj (projGrading K n), u ≫ projectiveStructure K n = q ∧ Matches p q u := by
  obtain ⟨C,hC⟩ := coordinate_cover p
  choose c v j hj eq using hC
  let d (i : C.I₀) := (Spec.preimage (C.f i ≫ q)).hom
  let a (i : C.I₀) := affinePoint (d i) (v i) (j i) (hj i)
  have he (i) : Spec.map (CommRingCat.ofHom (d i)) = C.f i ≫ q := Spec.map_preimage _
  have glue (i l : C.I₀) : pullback.fst (C.f i) (C.f l) ≫ a i =
      pullback.snd (C.f i) (C.f l) ≫ a l := by
    apply affinePoint_transfer _ _ (c := c i) (d := c l)
    · rw [← eq, ← eq, pullback.condition_assoc]
    · rw [he, he, pullback.condition_assoc]
  let u := C.openCover.glueMorphisms a glue
  have hu (i : C.I₀) : C.f i ≫ u = a i := C.openCover.ι_glueMorphisms a glue i
  refine ⟨u,?_,?_⟩
  · apply C.openCover.hom_ext
    intro i
    change C.f i ≫ u ≫ _ = C.f i ≫ q
    rw [← Category.assoc,hu,affinePoint_over,he]
  intro A _ x r s w t ht hx hq
  apply Scheme.Cover.hom_ext (C.openCover.pullback₁ x)
  intro i
  let l := pullback.fst x (C.f i)
  let m := pullback.snd x (C.f i)
  have hm : l ≫ x = m ≫ C.f i := pullback.condition
  change l ≫ x ≫ u = l ≫ _
  rw [← Category.assoc,hm,Category.assoc,hu]
  apply affinePoint_transfer _ _ (c := c i) (d := r)
  · rw [← eq,← hx,← Category.assoc,← hm,Category.assoc]
  · rw [he,← hq,← Category.assoc,← hm,Category.assoc]

namespace Matches
variable {p : X ⟶ Proj (projGrading k n)} {q : X ⟶ Spec (.of K)}
    {u u' : X ⟶ Proj (projGrading K n)}

theorem comp (h : Matches p q u) (f : Y ⟶ X) : Matches (f ≫ p) (f ≫ q) (f ≫ u) := by
  intro A _ x c d v i hi hx hq
  rw [← Category.assoc] at hx hq ⊢
  exact h _ _ _ _ _ _ _ hx hq

theorem unique (h : Matches p q u) (h' : Matches p q u') : u = u' := by
  obtain ⟨C,hC⟩ := coordinate_cover p
  apply C.openCover.hom_ext
  intro t
  obtain ⟨c,v,i,hi,he⟩ := hC t
  let d := (Spec.preimage (C.f t ≫ q)).hom
  have hd : C.f t ≫ q = Spec.map (CommRingCat.ofHom d) := (Spec.map_preimage _).symm
  exact (h _ _ _ _ _ _ _ he hd).trans (h' _ _ _ _ _ _ _ he hd).symm

theorem reverse (h : Matches p (u ≫ projectiveStructure K n) u) :
    Matches u (p ≫ projectiveStructure k n) p := by
  intro A _ x c d v i hi hx hd
  obtain ⟨C,hC⟩ := coordinate_cover (x ≫ p)
  apply C.openCover.hom_ext
  intro t
  obtain ⟨a,w,j,hj,he⟩ := hC t
  let y := C.f t
  rw [← Category.assoc] at he
  let b := ((Spec.preimage y).hom.comp c)
  have hy : (y ≫ x) ≫ u = y ≫ affinePoint c v i hi := by
    rw [Category.assoc,hx]
  have hb : (y ≫ x) ≫ u ≫ projectiveStructure K n = Spec.map (CommRingCat.ofHom b) := by
    rw [← Category.assoc,hy,Category.assoc,affinePoint_over,← Spec.map_preimage y,
      ← Spec.map_comp]
    rfl
  have hh := h _ _ a b w j hj he hb
  change y ≫ x ≫ p = y ≫ _
  rw [← Category.assoc,he,affinePoint_natural_morphism d]
  have ed : (Spec.preimage y).hom.comp d = a := by
    have H := congrArg (fun m => y ≫ m) hd
    dsimp only at H
    rw [← Category.assoc,← Category.assoc,he,affinePoint_over] at H
    have h' := congrArg (fun m => (Spec.preimage m).hom) H
    simpa only [Spec.preimage_comp,Spec.preimage_map,CommRingCat.hom_comp,
      CommRingCat.hom_ofHom] using h'.symm
  rw [ed]
  rw [hy,affinePoint_natural_morphism] at hh
  exact change_coordinates hh.symm a

end Matches

end
end ConjectureE.ProjectiveSpace
