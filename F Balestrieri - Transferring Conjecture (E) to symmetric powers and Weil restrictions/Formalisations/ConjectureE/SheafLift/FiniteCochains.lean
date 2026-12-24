import ConjectureE.SheafLift.GaloisLevels
import ConjectureE.SheafLift.RelativeCocycles

/-! # Killing a finite collection of low-degree obstructions -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} (p : X ⟶ space k) (n : ℕ)
    {A : Ab X} {E F : Level k}

abbrev atLevel (A : Ab X) (E : Level k) := Sec A (baseTest p E)

def FiniteRepresentative : Prop :=
  ∀ c : GeometricH2 p n, ∃ E : Level k, ∃ x, geoClass p n E x = c

def FiniteEquality : Prop :=
  ∀ (E : Level k) (x y : atLevel p (two (rootsOfUnity X n)) E),
    geoClass p n E x = geoClass p n E y →
    ∃ (F : Level k) (h : E ≤ F), Lifts (rootsOfUnity X n) (res _ (down p h) (x-y))

def FirstDies : Prop :=
  ∀ (E : Level k) (y : atLevel p (one (rootsOfUnity X n)) E),
    atTest (last (rootsOfUnity X n)) _ y = 0 →
    ∃ (F : Level k) (h : E ≤ F) (c : atLevel p (mid (rootsOfUnity X n)) F),
      atTest (step (rootsOfUnity X n)) _ c = res _ (down p h) y

theorem finite_stage {ι : Type*} [Finite ι] (P : ι → ∀ {F : Level k}, E ≤ F → Prop)
    (h : ∀ i, ∃ (F : Level k) (e : E ≤ F), P i e)
    (up : ∀ i {F H : Level k} (e : E ≤ F) (u : F ≤ H), P i e → P i (e.trans u)) :
    ∃ (F : Level k) (e : E ≤ F), ∀ i, P i e := by
  choose D e he using h
  obtain ⟨M,hM⟩ := Finite.bddAbove_range D
  exact ⟨E ⊔ M,le_sup_left,fun i =>
    up i (e i) (le_sup_of_le_right (hM ⟨i,rfl⟩)) (he i)⟩

theorem descend_equalities {ι : Type*} [Finite ι] (h : FiniteEquality p n)
    (x y : ι → atLevel p (two (rootsOfUnity X n)) E)
    (e : ∀ i, geoClass p n E (x i) = geoClass p n E (y i)) :
    ∃ (F : Level k) (u : E ≤ F), ∀ i, Lifts (rootsOfUnity X n) (res _ (down p u) (x i-y i)) := by
  apply finite_stage (E := E)
    (fun i {_} u => Lifts (rootsOfUnity X n) (res _ (down p u) (x i-y i)))
    (fun i => h E (x i) (y i) (e i))
  intro i F H e u hl
  simpa only [res_comp,down_comp] using hl.restrict (down p u)

theorem descend_first {ι : Type*} [Finite ι] (h : FirstDies p n)
    (y : ι → atLevel p (one (rootsOfUnity X n)) E)
    (e : ∀ i, atTest (last (rootsOfUnity X n)) _ (y i) = 0) :
    ∃ (F : Level k) (u : E ≤ F), ∀ i, ∃ c, atTest (step (rootsOfUnity X n)) _ c =
      res _ (down p u) (y i) := by
  apply finite_stage (E := E)
    (fun i {_} u => ∃ c, atTest (step (rootsOfUnity X n)) _ c = res _ (down p u) (y i))
    (fun i => h E _ (e i))
  rintro i F H e u ⟨c,hc⟩
  exact ⟨res _ (down p u) c,by rw [natural,hc,res_comp,down_comp]⟩

theorem res_conjugate (h : E ≤ F) (g : Gal(F/k)) (x : atLevel p A E) :
    res A (conjugate p g) (res A (down p h) x) =
      res A (down p h) (res A (conjugate p (restrictGal h g)) x) := by
  rw [res_comp,res_comp,conjugate_down]

theorem member_square (i : Y ⟶ X) (h : E ≤ F) :
    (memberMap p n i F).Square (memberMap p n i E) (down p h) (down (i ≫ p) h) :=
  rootsSquare n i _ _ _ _ _ _ (scalarMap_natural p i (embedding h)).symm

theorem member_galois (i : Y ⟶ X) (g : Gal(E/k)) :
    (memberMap p n i E).Square (memberMap p n i E) (conjugate p g) (conjugate (i ≫ p) g) :=
  rootsSquare n i _ _ _ _ _ _ (scalarAutomorphism_natural p i g).symm

theorem member_global (i : Y ⟶ X) (E : Level k) :
    (memberMap p n i E).Square (rootsGlobal n i) (structureArrow p E) (structureArrow (i ≫ p) E) :=
  rootsSquare n i _ _ _ _ _ _ (LocalBaseChange.map_projection E i p)

def liftCochain (h : E ≤ F) (a : Gal(E/k) → atLevel p A E) (g : Gal(F/k)) :=
  res A (down p h) (a (restrictGal h g))

theorem lift_boundary (h : E ≤ F) (a : Gal(E/k) → atLevel p A E) (g l : Gal(F/k)) :
    coboundary (conjugate p) (liftCochain p h a) g l =
      res A (down p h) (coboundary (conjugate p) a (restrictGal h g) (restrictGal h l)) := by
  rw [coboundary,coboundary,liftCochain,liftCochain,liftCochain,res_conjugate,
    restrictGal_mul,map_sub,map_add]

theorem lift_equalities (h : E ≤ F) (x : atLevel p (two A) E)
    (a : Gal(E/k) → atLevel p (one A) E)
    (ha : ∀ g, atTest (last A) _ (a g) = res (two A) (conjugate p g) x - x) (g : Gal(F/k)) :
    atTest (last A) _ (liftCochain p h a g) =
      res (two A) (conjugate p g) (res _ (down p h) x) - res _ (down p h) x := by
  rw [liftCochain,natural,ha,res_conjugate,map_sub]

theorem lift_member (i : Y ⟶ X) (h : E ≤ F) (x : atLevel p (two (rootsOfUnity X n)) E)
    (b : global (two (rootsOfUnity Y n))) (y : atLevel (i ≫ p) (one (rootsOfUnity Y n)) E)
    (hy : atTest (last (rootsOfUnity Y n)) _ y = (memberMap p n i E).second x -
      res _ (structureArrow (i ≫ p) E) b) :
    atTest (last (rootsOfUnity Y n)) _ (res _ (down (i ≫ p) h) y) =
      (memberMap p n i F).second (res _ (down p h) x) -
        res _ (structureArrow (i ≫ p) F) b := by
  rw [natural,hy,map_sub,(member_square p n i h).second,res_comp,
    (Brauer.terminalTest Y).hom_ext (down (i ≫ p) h ≫ structureArrow (i ≫ p) E)
      (structureArrow (i ≫ p) F)]

end
end ConjectureE.SheafLift
