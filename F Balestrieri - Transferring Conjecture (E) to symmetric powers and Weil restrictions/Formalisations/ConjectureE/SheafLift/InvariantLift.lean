import ConjectureE.SheafLift.GeometricObstruction
import ConjectureE.SheafLift.DescentObstruction

/-! # Arithmetic descent from compatible cochains -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] inverse_additive inverse_left

attribute [local instance] field_etale
variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ space k) {E F : Level k}

variable {n m : ℕ}

theorem chain_square (A : Ab X) (h : E ≤ F) (g : Gal(F/k)) :
    (ChainMap.restrict A (down p h)).Square (ChainMap.restrict A (down p h))
      (conjugate p (restrictGal h g)) (conjugate p g) :=
  ⟨fun x => (res_conjugate p h g x).symm,fun x => (res_conjugate p h g x).symm,
    fun x => (res_conjugate p h g x).symm,fun x => (res_conjugate p h g x).symm⟩

def HasArithmeticLift (p : X ⟶ space k) (n : ℕ) (u : GeometricH2 p n) : Prop :=
  ∃ (m : ℕ), 0 < m ∧ ∃ (e : n ∣ m) (x : Sheaf.H.{0} (rootsOfUnity X m) 2),
    geomRestriction p m x = increase e u

theorem descend_cochains [NumberField k] [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (hn : 0 < n) (z : atLevel p (two (rootsOfUnity X n)) E)
    (a : Gal(E/k) → atLevel p (one (rootsOfUnity X n)) E)
    (b : Gal(E/k) → Gal(E/k) → atLevel p (mid (rootsOfUnity X n)) E)
    (ha : ∀ g, atTest (last (rootsOfUnity X n)) _ (a g) = res _ (conjugate p g) z - z)
    (hb : ∀ g j, atTest (step (rootsOfUnity X n)) _ (b g j) =
      coboundary (conjugate p) a g j) :
    HasArithmeticLift p n (geoClass p n E z) := by
  obtain ⟨c,hc,he⟩ := obstruction (base_torsor p E) a b hb
  obtain ⟨F,h,m,hm,e,d,hd⟩ := obstruction_killed p hn c hc
  let f := (changeCoeff (larger X e) (baseTest p F)).comp
    (ChainMap.restrict (rootsOfUnity X n) (down p h))
  have sq (g : Gal(F/k)) : f.Square f (conjugate p (restrictGal h g)) (conjugate p g) :=
    (chain_square p _ h g).comp (change_square_same _ _)
  obtain ⟨x,hx⟩ := descend_changed (base_torsor p F) (restrictGal h) (restrictGal_mul h)
    f sq z a b ha hb d (by
      intro g j l
      rw [he,f.inc,hd]
      rfl)
  refine ⟨m,hm,e,cohom _ x,?_⟩
  have H : geoClass p m F (res _ (structureArrow p F) x) =
      geoClass p m F (f.second z) := by
    apply cohom_eq.mpr
    rw [← map_sub]
    exact (toGeometric m _ _ (level_fst p F)).lifts hx
  rw [geoClass_global] at H
  refine H.trans ?_
  change geoClass p m F ((changeCoeff (larger X e) _).second (res _ (down p h) z)) = _
  rw [level_change,geoClass_down]

theorem descend_class [NumberField k] [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (hn : 0 < n) (hx : FirstZero p n) (z : atLevel p (two (rootsOfUnity X n)) E)
    (a : Gal(E/k) → atLevel p (one (rootsOfUnity X n)) E)
    (ha : ∀ g, atTest (last (rootsOfUnity X n)) _ (a g) = res _ (conjugate p g) z - z) :
    HasArithmeticLift p n (geoClass p n E z) := by
  let c := fun u : Gal(E/k) × Gal(E/k) => coboundary (conjugate p) a u.1 u.2
  have hc (u) : atTest (last (rootsOfUnity X n)) _ (c u) = 0 := by
    unfold c coboundary
    rw [map_sub,map_add,natural,ha,ha,ha,map_sub,res_comp,conjugate_mul]
    abel
  obtain ⟨F,h,hb⟩ := descend_first p n (ChartAt.first_dies hn hx) c hc
  choose b he using hb
  rw [← geoClass_down p n h z]
  apply descend_cochains p hn _ (liftCochain p h a)
    (fun g j => b (restrictGal h g,restrictGal h j)) (lift_equalities p h z a ha)
  intro g j
  rw [lift_boundary]
  exact he _

/-- An invariant geometric Kummer class on a smooth proper variety over
a number field descends after pushing it to a multiple of its level,
provided geometric H¹ vanishes at the original level. -/
theorem invariant_lift [NumberField k] [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (hn : 0 < n) (hx : FirstZero p n) (u : invariantH2 p n) :
    HasArithmeticLift p n u.val := by
  obtain ⟨E,z,hz⟩ := ChartAt.finite_representative (p := p) hn u.val
  have he (g : Gal(E/k)) : geoClass p n E (res _ (conjugate p g) z) = geoClass p n E z := by
    rw [geoClass_conjugate,hz]
    exact u.property _
  obtain ⟨F,h,hf⟩ := descend_equalities p n (ChartAt.finite_equality hn) _ _ he
  have lift (g : Gal(F/k)) : Lifts (rootsOfUnity X n)
      (res _ (conjugate p g) (res _ (down p h) z) - res _ (down p h) z) := by
    rw [res_conjugate,← map_sub]
    exact hf _
  unfold Lifts at lift
  choose a ha using lift
  rw [← hz,← geoClass_down p n h z]
  exact descend_class p hn hx _ a ha

end
end ConjectureE.SheafLift.Third
