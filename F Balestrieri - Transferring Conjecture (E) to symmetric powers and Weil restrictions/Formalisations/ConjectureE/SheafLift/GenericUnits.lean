import ConjectureE.SheafLift.RationalGerms

/-! # Recognition of rational and regular units inside the injective resolution -/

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

theorem restrict_injective [IrreducibleSpace U.left] [Nonempty V.left] (A : Ab X)
    (i : V ⟶ U) : Function.Injective (restrict A i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (supported A U) x
  change restrict A i (gen A U y) = 0 at hx
  rw [← gen_res] at hx
  obtain ⟨W,j,hW,hj⟩ := gen_refine hx (𝟙 V)
  rw [Category.comp_id,res_comp] at hj
  exact gen_of_nonempty _ hj

theorem unit_fraction [IsIntegral U.left] [IsAffine U.left] {x : Sec (mid G) U}
    (h : gen (one G) U (atTest (step G) U x) = 0) :
    ∃ a b : Γ(U.left,⊤), a ≠ 0 ∧ b ≠ 0 ∧ gen (mid G) U x = log U a - log U b := by
  obtain ⟨s,hs,he⟩ := gen_basic h
  let V := basic U s
  let i := away U s
  haveI : IsIntegral V.left := basic_integral hs
  rw [← natural] at he
  obtain ⟨u,hu⟩ := as_unit he
  letI := i.left.appTop.hom.toAlgebra
  haveI : IsLocalization.Away s Γ(V.left,⊤) := basic_algebra s
  obtain ⟨⟨a,t⟩,ht⟩ := IsLocalization.surj (Submonoid.powers s) u.val
  change u.val * i.left.appTop.hom t.val = i.left.appTop.hom a at ht
  have hb : i.left.appTop.hom t.val ≠ 0 :=
    (IsLocalization.map_units Γ(V.left,⊤) t).ne_zero
  have hinj := app_injective i
  have ha := (map_ne_zero_iff _ hinj).mp (ht ▸ mul_ne_zero u.ne_zero hb)
  have ht' := (map_ne_zero_iff _ hinj).mp hb
  refine ⟨a,t.val,ha,ht',restrict_injective _ i ?_⟩
  rw [← gen_res,← hu,map_sub,log_res i ha,log_res i ht',← ht,
    log_mul u.ne_zero hb,log_unit,add_sub_cancel_right]

theorem gen_step_injective [IsIntegral U.left] {x : Sec (mid G) U}
    (h : gen (mid G) U x = 0) (e : atTest (step G) U x = 0) : x = 0 := by
  obtain ⟨u,rfl⟩ := as_unit e
  have hu : u = 1 := by
    apply Units.ext
    apply log_injective (U := U) u.ne_zero one_ne_zero
    rw [log_unit,h]
    have he := log_mul (U := U) one_ne_zero one_ne_zero
    rw [one_mul] at he
    exact (add_left_cancel ((add_zero _).trans he))
  rw [hu]
  exact (add_left_cancel (a := UnitChart.unit U 1)
    ((UnitChart.unit_mul (V := U) 1 1).symm.trans
      (by rw [one_mul,add_zero])))

variable {k : Type} [Field k] (p : X ⟶ space k) [Smooth p]

include p in
theorem pointed (U : X.Etale) (x : U.left) :
    ∃ (V : X.Etale) (i : V ⟶ U), IsIntegral V.left ∧ IsAffine V.left ∧
      IsOpenImmersion i.left ∧ x ∈ Set.range i.left := by
  obtain ⟨B,hB,j,_,hj⟩ := integral_chart (U.hom ≫ p) x
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (j ≫ U.hom) (inferInstance : Etale (j ≫ U.hom))
  let i : V ⟶ U := MorphismProperty.Over.homMk j rfl
  exact ⟨V,i,(affine_isIntegral_iff B).mpr hB,
    inferInstanceAs (IsAffine (Spec B)),inferInstanceAs (IsOpenImmersion j),hj⟩

include p in
theorem step_injective {x : Sec (mid G) U}
    (h : gen (mid G) U x = 0) (e : atTest (step G) U x = 0) : x = 0 := by
  apply eq_locally
  intro t
  obtain ⟨V,i,_,_,_,s,hs⟩ := pointed p U t
  refine ⟨V,i,s,hs,?_⟩
  rw [map_zero]
  exact gen_step_injective (by rw [gen_res,h,map_zero]) (by rw [natural,e,map_zero])
end
end ConjectureE.SheafLift.Support
