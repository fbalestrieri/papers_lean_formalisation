import ConjectureE.SheafLift.UniversalRoot

/-! # Kummer torsors are locally represented by finite étale schemes -/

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

variable {X : Scheme.{0}} {U V R : X.Etale} {A : Ab X}

/-- A finite étale scheme representing the sheaf of lifts of `z` over `U`. -/
structure LiftModel (z : global (nextObj A)) (U : X.Etale) where
  T : X.Etale
  l : T ⟶ U
  finite : IsFinite l.left
  surjective : Surjective l.left
  x : Sec (mid A) T
  eq : atTest (proj A) _ x = onTest z T
  universal : ∀ {V : X.Etale} (f : V ⟶ U) (v : Sec (mid A) V),
    atTest (proj A) _ v = onTest z V → ∃! c : V ⟶ T, c ≫ l = f ∧ res _ c x = v

attribute [instance] LiftModel.finite LiftModel.surjective

namespace KummerChart

variable {n : ℕ} (z : global (nextObj (M X n)))

abbrev unitsClass := atTest (classMap X n) _ z

theorem coordinate (b : Sec (mid (G X)) U)
    (hb : atTest (proj (G X)) _ b = onTest (unitsClass z) U) (a : Sec (G X) U)
    (ha : atTest (Injective.ι (G X)) _ a = atTest (power X n) _ (onTest z U) - n • b)
    (f : V ⟶ U) (v : Sec (mid (M X n)) V) (hv : atTest (proj (M X n)) _ v = onTest z V) :
    ∃ r : Sec (G X) V, n • r = res _ f a ∧
      atTest (Injective.ι (G X)) _ r = atTest (liftMap X n) _ v - res _ f b := by
  obtain ⟨r,hr⟩ := exact_at (G X) _ (atTest (liftMap X n) _ v - res _ f b) (by
    rw [map_sub,natural,hb,onTest_res,proj_lift,hv,onTest,natural,sub_self])
  refine ⟨r,atTest_injective (Injective.ι (G X)) _ ?_,hr⟩
  rw [map_nsmul,hr,smul_sub,← power_lift,hv,natural (Injective.ι (G X)) f,ha,map_sub,map_nsmul,← natural,onTest_res]

theorem model [CompactSpace U.left] (hn : IsUnit (n : Γ(U.left,⊤))) (b : Sec (mid (G X)) U)
    (hb : atTest (proj (G X)) _ b = onTest (unitsClass z) U) : Nonempty (LiftModel z U) := by
  have hb' : atTest (proj (G X)) _ b = atTest (classMap X n) _ (onTest z U) := by
    rw [hb]
    exact (natural (classMap X n) (toTop U) z).symm
  obtain ⟨a,ha⟩ := datum n _ b hb'
  obtain ⟨T,l,hl,hs,w,hw,h⟩ := root_test U n hn a
  haveI : CompactSpace T.left := QuasiCompact.compactSpace_of_compactSpace l.left
  let t := atTest (Injective.ι (G X)) _ w + res _ l b
  have ht : atTest (proj (G X)) _ t = atTest (classMap X n) _ (onTest z T) := by
    dsimp only [t]
    rw [map_add,proj_zero,zero_add,natural,hb',← natural,onTest_res]
  have he : n • t = atTest (power X n) _ (onTest z T) := by
    dsimp only [t]
    rw [smul_add,← map_nsmul,hw,natural,ha,map_sub,map_nsmul,sub_add_cancel,← natural,onTest_res]
  obtain ⟨x,hx,hx'⟩ := lift_test n _ t ht he
  refine ⟨⟨T,l,hl,hs,x,hx,?_⟩⟩
  intro V f v hv
  obtain ⟨r,hr,hr'⟩ := coordinate z b hb a ha f v hv
  obtain ⟨c,⟨hc,ec⟩,uniq⟩ := h f r hr
  refine ⟨c,⟨hc,separate n ?_ ?_⟩,?_⟩
  · rw [natural,hx,onTest_res,hv]
  · rw [natural,hx']
    dsimp only [t]
    rw [map_add,← natural,ec,hr',res_comp,hc,sub_add_cancel]
  rintro d ⟨hd,ed⟩
  apply uniq d
  refine ⟨hd,atTest_injective (Injective.ι (G X)) _ ?_⟩
  rw [natural,hr',← ed,natural,hx']
  dsimp only [t]
  rw [map_add,res_comp,hd,add_sub_cancel_right]

theorem around {k : Type} [Field k] [CharZero k] (p : X ⟶ space k) (hn : 0 < n) (t : X) :
    ∃ O : X.Opens, t ∈ O ∧ Nonempty (LiftModel z (openTest O)) := by
  obtain ⟨W,ht,b,hb⟩ := UnitChart.trivial_near (unitsClass z) t
  obtain ⟨_,⟨O,hO,rfl⟩,htO,e⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open ht W.isOpen
  let f : openTest O ⟶ openTest W := MorphismProperty.Over.homMk (X.homOfLE (show O ≤ W from e))
    (X.homOfLE_ι e)
  haveI : IsAffine (openTest O).left := hO
  exact ⟨O,htO,model z (n_unit ((openTest O).hom ≫ p) hn) (res _ f b)
    (by rw [natural,hb,onTest_res])⟩

end KummerChart

end
end ConjectureE.SheafLift
