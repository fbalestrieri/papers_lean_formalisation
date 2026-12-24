import ConjectureE.SheafLift.FiniteCochains

/-! # Descent from geometric cohomology to finite Galois extensions -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} (p : X ⟶ space k) (n : ℕ)
    (i : Y ⟶ X) {E F : Level k}

abbrev relativeTerm (a : Gal(E/k) → atLevel p (one (rootsOfUnity X n)) E)
    (y : atLevel (i ≫ p) (one (rootsOfUnity Y n)) E) (g : Gal(E/k)) :=
  (memberMap p n i E).first (a g) - (res _ (conjugate (i ≫ p) g) y - y)

theorem lift_difference (h : E ≤ F) (a : Gal(E/k) → atLevel p (one (rootsOfUnity X n)) E)
    (y : atLevel (i ≫ p) (one (rootsOfUnity Y n)) E) (g : Gal(F/k)) :
    relativeTerm p n i (liftCochain p h a) (res _ (down (i ≫ p) h) y) g =
      res _ (down (i ≫ p) h) (relativeTerm p n i a y (restrictGal h g)) := by
  rw [relativeTerm,relativeTerm,liftCochain,(member_square p n i h).first,res_conjugate,
    map_sub,map_sub]

theorem descend_relative [Smooth p] [Smooth (i ≫ p)]
    (constants : ∀ F : Level k, Function.Bijective (memberMap p n i F).coeff)
    (hx : FirstDies p n) (hy : FirstDies (i ≫ p) n)
    (x : atLevel p (two (rootsOfUnity X n)) E)
    (a : Gal(E/k) → atLevel p (one (rootsOfUnity X n)) E)
    (ha : ∀ g, atTest (last (rootsOfUnity X n)) _ (a g) =
      res (two (rootsOfUnity X n)) (conjugate p g) x - x)
    (b : global (two (rootsOfUnity Y n))) (y : atLevel (i ≫ p) (one (rootsOfUnity Y n)) E)
    (hb : atTest (last (rootsOfUnity Y n)) _ y = (memberMap p n i E).second x -
      res _ (structureArrow (i ≫ p) E) b) :
    cohom _ b ∈ (rootsPullback i n 2).range := by
  let c := fun z : Gal(E/k) × Gal(E/k) => coboundary (conjugate p) a z.1 z.2
  have hc (z) : atTest (last (rootsOfUnity X n)) _ (c z) = 0 := by
    unfold c coboundary
    rw [map_sub,map_add,natural,ha,ha,ha,map_sub,res_comp,conjugate_mul]
    abel
  have hd (g : Gal(E/k)) : atTest (last (rootsOfUnity Y n)) _ (relativeTerm p n i a y g) = 0 := by
    rw [relativeTerm,map_sub,← (memberMap p n i E).last_comm,ha,map_sub,(member_galois p n i g).second,
      map_sub,natural,hb,map_sub,res_comp,(base_torsor (i ≫ p) E).over]
    abel
  obtain ⟨L,u,hl⟩ := descend_first p n hx c hc
  obtain ⟨M,v,hm⟩ := descend_first (i ≫ p) n hy _ hd
  let F := L ⊔ M
  have e : L ≤ F := le_sup_left
  have f : M ≤ F := le_sup_right
  let w := u.trans e
  have H (g t : Gal(F/k)) : ∃ d, atTest (step (rootsOfUnity X n)) _ d =
      coboundary (conjugate p) (liftCochain p w a) g t := by
    obtain ⟨d,h⟩ := hl (restrictGal w g,restrictGal w t)
    refine ⟨res _ (down p e) d,?_⟩
    rw [natural,h,res_comp,down_comp,lift_boundary]
  have H' (g : Gal(F/k)) : ∃ d, atTest (step (rootsOfUnity Y n)) _ d =
      relativeTerm p n i (liftCochain p w a) (res _ (down (i ≫ p) w) y) g := by
    obtain ⟨d,h⟩ := hm (restrictGal w g)
    refine ⟨res _ (down (i ≫ p) f) d,?_⟩
    rw [natural,h,res_comp,down_comp,lift_difference]
  obtain ⟨z,hz⟩ := relative_descent (base_torsor p F) (base_torsor (i ≫ p) F)
    _ _ (member_global p n i F) (constants F) (member_galois p n i)
    _ b _ _ (lift_equalities p w x a ha) (lift_member p n i w x b y hb) H H'
  exact ⟨cohom _ z,(roots_cohom n i z).symm.trans (cohom_eq.mpr hz)⟩

theorem finite_level_descent [Smooth p] [Smooth (i ≫ p)]
    (constants : ∀ F : Level k, Function.Bijective (memberMap p n i F).coeff)
    (rep : FiniteRepresentative p n)
    (eq : FiniteEquality p n) (eq' : FiniteEquality (i ≫ p) n)
    (hx : FirstDies p n) (hy : FirstDies (i ≫ p) n)
    (v : Sheaf.H.{0} (rootsOfUnity Y n) 2)
    (c : invariantH2 p n) (hv : geometricPullback p i n c.val = geomRestriction (i ≫ p) n v) :
    v ∈ (rootsPullback i n 2).range := by
  obtain ⟨b,rfl⟩ := cohom_surjective _ v
  obtain ⟨E,z,hz⟩ := rep c.val
  have he (g : Gal(E/k)) : geoClass p n E (res _ (conjugate p g) z) = geoClass p n E z := by
    rw [geoClass_conjugate,hz]
    exact c.property _
  have hev : geoClass (i ≫ p) n E ((memberMap p n i E).second z) =
      geoClass (i ≫ p) n E (res _ (structureArrow (i ≫ p) E) b) := by
    rw [geoClass_member,geoClass_global,hz,hv]
  obtain ⟨L,u,hl⟩ := descend_equalities p n eq _ _ he
  obtain ⟨M,w,hm⟩ := eq' E _ _ hev
  let F := L ⊔ M
  have e : L ≤ F := le_sup_left
  have e' : M ≤ F := le_sup_right
  let h := u.trans e
  have h₁ (g : Gal(F/k)) : Lifts (rootsOfUnity X n)
      (res _ (conjugate p g) (res _ (down p h) z) - res _ (down p h) z) := by
    have H := (hl (restrictGal h g)).restrict (down p e)
    rw [res_comp,down_comp,map_sub] at H
    rw [res_conjugate]
    exact H
  have h₂ : Lifts (rootsOfUnity Y n)
      ((memberMap p n i F).second (res _ (down p h) z) -
        res _ (structureArrow (i ≫ p) F) b) := by
    have H := hm.restrict (down (i ≫ p) e')
    rw [res_comp,down_comp,map_sub,res_comp,
      (Brauer.terminalTest Y).hom_ext (down (i ≫ p) (w.trans e') ≫ structureArrow (i ≫ p) E)
        (structureArrow (i ≫ p) F)] at H
    rw [(member_square p n i h).second]
    exact H
  unfold Lifts at h₁
  choose a ha using h₁
  obtain ⟨y,hb⟩ := h₂
  exact descend_relative p n i constants hx hy _ a ha b y hb

end
end ConjectureE.SheafLift
