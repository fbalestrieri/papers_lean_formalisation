import ConjectureE.GeometricCohomology.KummerPurity

/-! # Differences of transition functions at a prime divisor -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Pic
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

open UnitChart Divisor ChowFiniteOrder

namespace Frame

variable {z w : Rep X} {A B : Frame z} {C D : Frame w}

/-- Use a common open neighbourhood to subtract two frames. -/
def diff (A : Frame z) (B : Frame w) : Frame (z-w) where
  test := Meet A.test B.test
  isOpen := inferInstance
  lift := A.here (fst _ _) - B.here (snd _ _)
  eq := by
    rw [map_sub, here_proj, here_proj]
    rw [← res_value (z-w) (toTop _), ← sections_apply, map_sub, sections_apply,
      sections_apply, map_sub, res_value, res_value]

theorem diff_mem {x : X} (ha : x ∈ A.domain) (hc : x ∈ C.domain) :
    x ∈ (diff A C).domain := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨c, he⟩ := hc
  obtain ⟨v, hv, -⟩ := Scheme.exists_preimage_of_isPullback (meet_square A.test C.test) a c he.symm
  change A.test.hom a ∈ Set.range (Meet A.test C.test).hom
  refine ⟨v, ?_⟩
  rw [← MorphismProperty.Over.w (fst A.test C.test), Scheme.Hom.comp_apply]
  exact congrArg A.test.hom hv

theorem diff_here (a : U ⟶ (diff A C).test) :
    (diff A C).here a = A.here (a ≫ fst _ _) - C.here (a ≫ snd _ _) := by
  change res _ a (A.here (fst _ _) - C.here (snd _ _)) = _
  rw [map_sub, here_res, here_res]

variable {R : CommRingCat.{0}} {p : Spec R ⟶ X}

theorem diff_ratio (ha : At p A) (hb : At p B) (hc : At p C) (hd : At p D) :
    ratio (A := diff A C) (B := diff B D) (p := p) (through_meet ha hc) (through_meet hb hd) =
      ratio ha hb / ratio hc hd := by
  let L := diff A C
  let M := diff B D
  let T := cross L M
  obtain ⟨i, hi⟩ := through_left p T (through_meet (through_meet ha hc) (through_meet hb hd))
  let a := left L M
  let b := right L M
  obtain ⟨u, hu⟩ := A.transition B (a ≫ fst _ _) (b ≫ fst _ _)
  obtain ⟨v, hv⟩ := C.transition D (a ≫ snd _ _) (b ≫ snd _ _)
  have he : UnitChart.unit T (u/v) = L.here a - M.here b := by
    rw [embed_div, hu, hv, diff_here, diff_here]
    abel
  rw [ratio_eq _ _ i hi a b he, ratio_eq ha hb i hi _ _ hu, ratio_eq hc hd i hi _ _ hv,
    map_div]

end Frame

end
end ConjectureE.SheafLift.Pic
