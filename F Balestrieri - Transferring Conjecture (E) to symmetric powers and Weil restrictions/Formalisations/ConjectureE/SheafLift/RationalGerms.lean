import ConjectureE.SheafLift.PrincipalGerms

/-! # Rational units as generic sections of the first injective sheaf -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Support
open Infinitesimal UnitChart
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {U V W T : X.Etale} {A B : Ab X}
local notation "G" => multiplicativeGroup X

/-- Extend the unit a on D(a) to the ambient injective sheaf. -/
def representative (U : X.Etale) (a : Γ(U.left,⊤)) : Sec (mid G) U :=
  (extend_mid (A := G) (away U a) (UnitChart.unit _ (away_unit U a).unit)).choose

abbrev log (U : X.Etale) (a : Γ(U.left,⊤)) := gen (mid G) U (representative U a)

theorem rep_res (f : V ⟶ U) (a : Γ(U.left,⊤))
    (h : IsUnit (f.left.appTop.hom a)) :
    res (mid G) f (representative U a) = UnitChart.unit V h.unit := by
  obtain ⟨j,rfl⟩ := factors_away f a h
  have he : res (mid G) (away U a) (representative U a) = UnitChart.unit _ (away_unit U a).unit :=
    (extend_mid (A := G) (away U a) (UnitChart.unit _ (away_unit U a).unit)).choose_spec
  rw [← res_comp,he,UnitChart.unit_res]
  apply congrArg (UnitChart.unit V)
  apply Units.ext
  change ((away U a).left.appTop ≫ j.left.appTop).hom a = _
  rw [← Scheme.Hom.comp_appTop]
  rfl

theorem log_unit (u : Γ(U.left,⊤)ˣ) : log U u.val = gen (mid G) U (UnitChart.unit U u) := by
  let f : U ⟶ U := 𝟙 U
  have h : IsUnit (f.left.appTop.hom u.val) := u.isUnit.map _
  have he := rep_res f u.val h
  unfold f at he
  rw [res_id] at he
  unfold log
  rw [he]
  have hu : h.unit = u := by
    apply Units.ext
    change (𝟙 U.left : U.left ⟶ U.left).appTop.hom u.val = _
    simp
  rw [hu]

theorem unit_step (u : Γ(U.left,⊤)ˣ) : atTest (step G) U (UnitChart.unit U u) = 0 :=
  step_zero _ _

theorem as_unit {x : Sec (mid G) U} (h : atTest (step G) U x = 0) :
    ∃ u : Γ(U.left,⊤)ˣ, UnitChart.unit U u = x := by
  obtain ⟨y,hy⟩ := step_exact _ x h
  obtain ⟨u,rfl⟩ := (sectionsUnits U).surjective y
  exact ⟨u.toMul,hy⟩

theorem rep_step [IsIntegral U.left] {a : Γ(U.left,⊤)} (ha : a ≠ 0) :
    gen (one G) U (atTest (step G) U (representative U a)) = 0 := by
  haveI := basic_nonempty (U := U) ha
  apply gen_of_nonempty (away U a)
  rw [← natural,rep_res _ _ (away_unit U a),unit_step]

variable [IsIntegral U.left] {a b : Γ(U.left,⊤)}

theorem log_mul (ha : a ≠ 0) (hb : b ≠ 0) :
    log U (a*b) = log U a + log U b := by
  let f := away U (a*b)
  haveI := basic_nonempty (U := U) (mul_ne_zero ha hb)
  have h := away_unit U (a*b)
  have h' := h
  rw [map_mul,IsUnit.mul_iff] at h'
  unfold log
  rw [← map_add]
  apply gen_eq_of_nonempty f
  rw [map_add,rep_res f _ h,rep_res f _ h'.1,rep_res f _ h'.2,← UnitChart.unit_mul]
  exact congrArg (UnitChart.unit _) (Units.ext (map_mul f.left.appTop.hom a b))

theorem log_pow (ha : a ≠ 0) (n : ℕ) :
    log U (a ^ n) = n • log U a := by
  induction n with
  | zero =>
    have h := log_mul (U := U) ha one_ne_zero
    rw [mul_one] at h
    simpa using (add_left_cancel (a := log U a) ((add_zero _).trans h)).symm
  | succ n ih =>
    rw [pow_succ,log_mul (pow_ne_zero n ha) ha,ih,add_smul,one_smul]

theorem log_injective (ha : a ≠ 0) (hb : b ≠ 0) (e : log U a = log U b) : a = b := by
  haveI := basic_nonempty (U := U) (mul_ne_zero ha hb)
  unfold log at e
  rw [← sub_eq_zero,← map_sub] at e
  obtain ⟨V,j,hV,hj⟩ := gen_refine e (away U (a*b))
  have h := away_unit U (a*b)
  rw [map_mul,IsUnit.mul_iff] at h
  rw [← res_comp,map_sub,rep_res _ _ h.1,rep_res _ _ h.2,map_sub,
    sub_eq_zero,UnitChart.unit_res,UnitChart.unit_res] at hj
  apply app_injective (away U (a*b))
  haveI := basic_integral (U := U) (mul_ne_zero ha hb)
  apply app_injective j
  exact congrArg Units.val (UnitChart.unit_injective V hj)

theorem log_res [IsIntegral V.left] (f : V ⟶ U) (ha : a ≠ 0) :
    restrict (mid G) f (log U a) = log V (f.left.appTop.hom a) := by
  let b := f.left.appTop.hom a
  let j := away V b
  have hb : b ≠ 0 := (map_ne_zero_iff _ (app_injective f)).mpr ha
  haveI := basic_nonempty (U := V) hb
  have hc : (j ≫ f : _ ⟶ U).left.appTop.hom a = j.left.appTop.hom b := by
    change (j.left ≫ f.left : _ ⟶ U.left).appTop.hom a = _
    rw [Scheme.Hom.comp_appTop]
    rfl
  have hu : IsUnit ((j ≫ f : _ ⟶ U).left.appTop.hom a) := hc.symm ▸ away_unit V b
  unfold log
  rw [← gen_res]
  apply gen_eq_of_nonempty j
  rw [res_comp,rep_res _ _ hu,rep_res _ _ (away_unit V b)]
end
end ConjectureE.SheafLift.Support
