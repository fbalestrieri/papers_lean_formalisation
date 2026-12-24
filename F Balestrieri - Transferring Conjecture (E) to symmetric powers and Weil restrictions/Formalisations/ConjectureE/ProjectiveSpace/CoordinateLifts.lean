import ConjectureE.EtaleLine.LineLifting
import ConjectureE.ProjectiveSpace.UniversalCoordinates

/-! # Lifting normalized projective coordinates through a finite étale cover -/

open AlgebraicGeometry CategoryTheory Polynomial
open ConjectureEGeometry.AuxiliaryProduct ConjectureE.EtaleLine
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k A : Type} [Field k] [CommRing A] {n : ℕ} (c : k →+* A)
    (v : Fin (n+1) → A) (i j : Fin (n+1))

def varying (l : Fin (n+1)) : A[X] := if l = j then X else C (v l)
def atInfinity (l : Fin (n+1)) : A[X] := if l = j then 1 else X * C (v l)

def line (hi : v i = 1) (h : i ≠ j) : Spec (.of A[X]) ⟶ Proj (projGrading k n) :=
  affinePoint (C.comp c) (varying v j) i (by simp [varying,h,hi])

def lineInfinity : Spec (.of A[X]) ⟶ Proj (projGrading k n) :=
  affinePoint (C.comp c) (atInfinity v j) j (by simp [atInfinity])

theorem line_transition (hi : v i = 1) (h : i ≠ j) :
    punctured (direct A) ≫ line c v i j hi h =
      punctured (reciprocal A) ≫ lineInfinity c v j := by
  have he : (direct A).toRingHom.comp (C.comp c) =
      (reciprocal A).toRingHom.comp (C.comp c) := by
    apply RingHom.ext
    intro r
    exact ((direct A).commutes (c r)).trans ((reciprocal A).commutes (c r)).symm
  simp only [line,lineInfinity,punctured,affinePoint_natural,he]
  refine affinePoint_scaled _ _ _ (reciprocal A X) ?_ _ _ _ _
  intro l
  dsimp only [Function.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  by_cases e : l = j
  · simp only [atInfinity,varying,if_pos e,map_one]
    exact ((mul_comm _ _).trans direct_inv).symm
  · simp only [atInfinity,varying,if_neg e,map_mul]
    exact congrArg (reciprocal A X * ·)
      (((reciprocal A).commutes (v l)).trans ((direct A).commutes (v l)).symm)

theorem line_at (hi : v i = 1) (h : i ≠ j) (r : A) (w : Fin (n+1) → A)
    (hw : ∀ l, w l = if l = j then r else v l) (hw₁ : w i = 1) :
    atCoord r ≫ line c v i j hi h = affinePoint c w i hw₁ := by
  have he : (evalRingHom r).comp (C.comp c) = c := by
    apply RingHom.ext
    intro a
    exact eval_C
  have hv : (evalRingHom r) ∘ varying v j = w := by
    funext l
    rw [hw]
    change eval r _ = _
    by_cases e : l = j <;> simp [varying,e]
  simp only [atCoord,line,affinePoint_natural,he,hv]

theorem atCoord_comp (d : A →+* k) (r : A) (e : d r = 1) :
    Spec.map (CommRingCat.ofHom d) ≫ atCoord r =
      Spec.map (CommRingCat.ofHom d) ≫ atCoord (1 : A) := by
  have he : d.comp (evalRingHom r) = d.comp (evalRingHom 1) := by
    apply Polynomial.ringHom_ext
    · intro a
      change d (eval r (C a)) = d (eval 1 (C a))
      rw [eval_C,eval_C]
    · change d (eval r X) = d (eval 1 X)
      rw [eval_X,eval_X,e,map_one]
  rw [atCoord,atCoord,← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp,he]

variable {T : Scheme.{0}} (p : T ⟶ Proj (projGrading k n)) [IsFinite p] [Etale p]
    (z : Spec (.of k) ⟶ T) (hz : z ≫ p = ones k n)
    (d : A →+* k) (hd : d.comp c = RingHom.id k)
    (hv : ∀ l, d (v l) = 1) (hi : v i = 1)

include hz hd hv hi in
/-- Move one coordinate at a time along a line extending over infinity.
Each move preserves the chosen lift over the all-ones point. -/
theorem lift_coordinates [CharZero k] :
    ∃ t : Spec (.of A) ⟶ T, t ≫ p = affinePoint c v i hi ∧
      Spec.map (CommRingCat.ofHom d) ≫ t = z := by
  letI : Algebra ℚ A := (c.comp (algebraMap ℚ k)).toAlgebra
  let w (S : Finset (Fin (n+1))) (l : Fin (n+1)) := if l ∈ S then v l else 1
  have hw (S) : w S i = 1 := by simp [w,hi]
  have H (S : Finset (Fin (n+1))) (e : i ∉ S) :
      ∃ t : Spec (.of A) ⟶ T, t ≫ p = affinePoint c (w S) i (hw S) ∧
        Spec.map (CommRingCat.ofHom d) ≫ t = z := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨Spec.map (CommRingCat.ofHom c) ≫ z, ?_, ?_⟩
      · rw [Category.assoc,hz,← ones_at i,affinePoint_natural]
        simp only [RingHom.comp_id,Function.comp_def,map_one,w,Finset.notMem_empty,
          if_false]
      · rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hd]
        change Spec.map (𝟙 _) ≫ z = z
        rw [Spec.map_id,Category.id_comp]
    | @insert j S hj ih =>
      rw [Finset.mem_insert, not_or] at e
      have hij : i ≠ j := e.1
      obtain ⟨s,hs,es⟩ := ih e.2
      have h₁ : s ≫ p = atCoord 1 ≫ line c (w S) i j (hw S) hij := by
        rw [hs,line_at _ _ _ _ _ _ _ (w S) _ (hw S)]
        intro l
        by_cases E : l = j <;> simp [E,w,hj]
      obtain ⟨t,ht,et⟩ := lift_line _ (line_transition c (w S) i j (hw S) hij) s h₁
      refine ⟨atCoord (v j) ≫ t, ?_, ?_⟩
      · rw [Category.assoc,ht]
        apply line_at
        intro l
        by_cases E : l = j <;> simp [E,w]
      · rw [← Category.assoc, atCoord_comp d _ (hv j), Category.assoc,et,es]
  obtain ⟨t,ht,et⟩ := H (Finset.univ.erase i) (Finset.notMem_erase i _)
  have he : w (Finset.univ.erase i) = v := by
    funext j
    by_cases e : j = i <;> simp [w,e,hi]
  exact ⟨t,by simpa only [he] using ht,et⟩

end
end ConjectureE.ProjectiveSpace
