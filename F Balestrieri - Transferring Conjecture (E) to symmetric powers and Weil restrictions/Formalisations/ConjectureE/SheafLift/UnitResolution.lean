import ConjectureE.SheafLift.GenericUnits

/-! # Generic lifting for the étale unit resolution -/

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

theorem factor_image (f : V ⟶ U) :
    ∃ (T : X.Etale) (i : T ⟶ U) (j : V ⟶ T), IsOpenImmersion i.left ∧
      Surjective j.left ∧ j ≫ i = f := by
  haveI := etale_arrow f
  let O : U.left.Opens := ⟨_,f.left.isOpenMap.isOpen_range⟩
  have he : Set.range (into U O).left = Set.range f.left := O.range_ι
  obtain ⟨j,hj⟩ := open_lift f (into U O) he.ge
  refine ⟨_,into U O,j,inferInstance,⟨fun y => ?_⟩,hj⟩
  obtain ⟨t,ht⟩ := (show O.ι y ∈ Set.range f.left from y.property)
  exact ⟨t,O.ι.isOpenEmbedding.injective
    ((congrArg (fun m => m.left t) hj).trans ht)⟩

theorem first_near [IsAffine U.left] (z : Sec (nextObj G) U) (u : U.left) :
    ∃ (T : X.Etale) (i : T ⟶ U), IsOpenImmersion i.left ∧ u ∈ Set.range i.left ∧
      ∃ x : Sec (mid G) T, atTest (proj G) T x = res _ i z := by
  obtain ⟨V,l,x,hV,_,hl,hx⟩ := sheafEpi_singleAffineCover (proj G) z
  have he : atTest (proj G) V x = res _ l z := hx
  obtain ⟨d,hd⟩ := UnitChart.datum l x _ he
  obtain ⟨v,hv⟩ := l.left.surjective u
  obtain ⟨b,hb,hb'⟩ := UnitChart.pointed l x d hd v
  let f := away V b
  let w := (away_unit V b).unit
  obtain ⟨T,i,j,_,_,hj⟩ := factor_image (f ≫ l)
  have hu : u ∈ Set.range i.left := by
    refine ⟨j.left ⟨v,hb⟩,?_⟩
    exact (congrArg (fun m => m.left ⟨v,hb⟩) hj).trans hv
  obtain ⟨y,hy⟩ := descend j (res _ f x - UnitChart.unit _ w) (by
    intro W a c hac
    apply UnitChart.adjusted l x d hd b hb' f w rfl
    rw [Category.assoc,Category.assoc,← hj,← Category.assoc,← Category.assoc,hac])
  refine ⟨T,i,inferInstance,hu,y,res_injective _ j ?_⟩
  rw [← natural,hy,map_sub,natural,he,res_comp,res_comp,hj]
  rw [UnitChart.unit,proj_zero,sub_zero]

theorem generic_step [IsIntegral U.left] {x : Sec (one G) U}
    (h : gen (two G) U (atTest (last G) U x) = 0) :
    ∃ t : Sec (mid G) U, gen (one G) U (atTest (step G) U t) = gen (one G) U x := by
  obtain ⟨V,i,_,⟨v⟩,hi⟩ := gen_open h
  obtain ⟨_,⟨O,hO,rfl⟩,hv,-⟩ := V.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ v) isOpen_univ
  let W := patch V O
  let f := into V O ≫ i
  haveI : IsAffine W.left := hO
  haveI : IsOpenImmersion f.left := inferInstanceAs (IsOpenImmersion ((into V O).left ≫ i.left))
  have he : atTest (last G) W (res _ f x) = 0 := by
    rw [natural,← res_comp,hi,map_zero]
  obtain ⟨z,hz⟩ := exact_at (nextObj G) W (res _ f x) he
  obtain ⟨T,g,hg,⟨w,hw⟩,y,hy⟩ := first_near z ⟨v,hv⟩
  haveI : Nonempty T.left := ⟨w⟩
  haveI : IsOpenImmersion (g ≫ f : T ⟶ U).left :=
    inferInstanceAs (IsOpenImmersion (g.left ≫ f.left))
  obtain ⟨t,ht⟩ := extend_mid (g ≫ f) y
  refine ⟨t,gen_eq_of_nonempty (g ≫ f) ?_⟩
  rw [← natural,ht,step_apply,hy,natural,hz,res_comp]

theorem supported_lift [IsIntegral U.left] {z : Sec (two G) U} (hz : gen (two G) U z = 0)
    (h : Lifts G z) : ∃ y : Sec (one G) U, atTest (last G) U y = z ∧ gen (one G) U y = 0 := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨t,ht⟩ := generic_step (x := x) (by rwa [hx])
  exact ⟨x - atTest (step G) U t,by rw [map_sub,hx,last_zero,sub_zero],
    by rw [map_sub,ht,sub_self]⟩
end
end ConjectureE.SheafLift.Support
