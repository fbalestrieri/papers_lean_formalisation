import ConjectureE.ProjectiveSpace.CoordinateTransport

/-! # Base change of projective space and its embeddings -/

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

variable (f : Spec (.of K) ⟶ Spec (.of k)) (n : ℕ)

def reduceScalars : Proj (projGrading K n) ⟶ Proj (projGrading k n) :=
  (transport_coordinates (𝟙 (Proj (projGrading K n))) (projectiveStructure K n ≫ f)).choose

theorem reduceScalars_over :
    reduceScalars f n ≫ projectiveStructure k n = projectiveStructure K n ≫ f :=
  (transport_coordinates (𝟙 _) _).choose_spec.1

theorem reduceScalars_matches (u : X ⟶ Proj (projGrading K n)) :
    Matches u ((u ≫ projectiveStructure K n) ≫ f) (u ≫ reduceScalars f n) := by
  have H := (transport_coordinates (𝟙 (Proj (projGrading K n)))
    (projectiveStructure K n ≫ f)).choose_spec.2.comp u
  rw [Category.comp_id,← Category.assoc] at H
  exact H

theorem reduceScalars_reverse (u : X ⟶ Proj (projGrading K n)) :
    Matches (u ≫ reduceScalars f n) (u ≫ projectiveStructure K n) u := by
  apply Matches.reverse
  rw [Category.assoc,reduceScalars_over,← Category.assoc]
  exact reduceScalars_matches f n u

theorem reduceScalars_eq {p : X ⟶ Proj (projGrading k n)}
    {s : X ⟶ Spec (.of K)} {u : X ⟶ Proj (projGrading K n)}
    (he : p ≫ projectiveStructure k n = s ≫ f)
    (hs : u ≫ projectiveStructure K n = s) (h : Matches p s u) :
    u ≫ reduceScalars f n = p := by
  subst s
  have H := h.reverse
  rw [he] at H
  exact (reduceScalars_matches f n u).unique H

theorem projective_square :
    IsPullback (reduceScalars f n) (projectiveStructure K n) (projectiveStructure k n) f := by
  apply IsPullback.mk' (reduceScalars_over f n)
  · intro T a b e e'
    have h := reduceScalars_reverse f n a
    rw [e,e'] at h
    exact h.unique (reduceScalars_reverse f n b)
  · intro T a b he
    obtain ⟨u,hs,h⟩ := transport_coordinates a b
    exact ⟨u,reduceScalars_eq f n he hs h,hs⟩

theorem reduceScalars_affinePoint (c : K →+* A) (d : k →+* A)
    (hc : Spec.map (CommRingCat.ofHom c) ≫ f = Spec.map (CommRingCat.ofHom d))
    (v : Fin (n+1) → A) (i : Fin (n+1)) (h : v i = 1) :
    affinePoint c v i h ≫ reduceScalars f n = affinePoint d v i h := by
  have H := reduceScalars_matches f n (affinePoint c v i h)
  simpa only [Category.id_comp] using H A (𝟙 _) c d v i h (Category.id_comp _)
    (by rw [Category.id_comp,affinePoint_over,hc])

variable {n}

/-- Extend an embedding without changing the dimension or coordinates. -/
theorem embedding_extension (p : X ⟶ Spec (.of k))
    (j : X ⟶ Proj (projGrading k n)) [IsClosedImmersion j]
    (hj : j ≫ projectiveStructure k n = p) :
    ∃ i : pullback p f ⟶ Proj (projGrading K n), IsClosedImmersion i ∧
      i ≫ projectiveStructure K n = pullback.snd p f ∧
      i ≫ reduceScalars f n = pullback.fst p f ≫ j ∧
      Matches (pullback.fst p f ≫ j) (pullback.snd p f) i := by
  obtain ⟨i,hi,h⟩ := transport_coordinates (pullback.fst p f ≫ j) (pullback.snd p f)
  have he := reduceScalars_eq f n (by rw [Category.assoc,hj,pullback.condition]) hi h
  refine ⟨i,?_,hi,he,h⟩
  have outer : IsPullback (pullback.fst p f) (i ≫ projectiveStructure K n)
      (j ≫ projectiveStructure k n) f := by
    rw [hi,hj]
    exact .of_hasPullback _ _
  exact MorphismProperty.of_isPullback (outer.of_bot he.symm (projective_square f n))
    (inferInstanceAs (IsClosedImmersion j))

end
end ConjectureE.ProjectiveSpace
