import ConjectureE.SheafLift.SheafDefect

/-! # Transport of cocycles to extensions and to rational points -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

attribute [local instance] inverse_additive inverse_left

variable {X Y : Scheme.{0}} {A : Ab Y} {B : Ab X} {T : Y.Etale}
    {G H : Type} [Group G] [Group H] {r : G → (T ⟶ T)} {c : G → G → Sec A T}

theorem HasDefect.restrict {z : Sec (two A) T} (d : HasDefect A r z c)
    {V : Y.Etale} (i : V ⟶ T) (φ : H →* G) (s : H → (V ⟶ V))
    (eq : ∀ h, i ≫ r (φ h) = s h ≫ i) :
    HasDefect A s (res (two A) i z) (fun g h => res A i (c (φ g) (φ h))) := by
  obtain ⟨y,b,hy,hb,e⟩ := d
  refine ⟨res (one A) i y,fun h => res (mid A) i (b (φ h)),?_,fun h => ?_,fun g h => ?_⟩
  · rw [natural,hy]
  · rw [natural,hb,map_sub,res_comp,res_comp,eq]
  · rw [natural,e,map_sub,map_add,res_comp,res_comp,eq,← map_mul φ]

theorem Lifts.restrict {z : Sec (two A) T} (l : Lifts A z) {V : Y.Etale} (i : V ⟶ T) :
    Lifts A (res (two A) i z) := by
  obtain ⟨y,rfl⟩ := l
  exact ⟨_,natural (last A) i y⟩

theorem mapStep (f : X ⟶ Y) (u : (etaleInverseImage f).obj A ⟶ B) :
    (etaleInverseImage f).map (step A) ≫ mapMid (etaleInverseImage f) (mapNext (etaleInverseImage f) u) =
    mapMid (etaleInverseImage f) u ≫ step B := by
  rw [step,step,Functor.map_comp,Category.assoc,mapMid_comm,mapNext_comm_assoc]

theorem HasDefect.atPoint {a : integers Y ⟶ two A} (d : HasDefect A r (value a T) c)
    (f : X ⟶ Y) (u : (etaleInverseImage f).obj A ⟶ B) {V : X.Etale}
    (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ f)
    (s : G → (V ⟶ V)) (eq : ∀ g, i ≫ (r g).left = (s g).left ≫ i) :
    HasDefect B s (value (pullGlobal f (mapNext (etaleInverseImage f) (mapNext (etaleInverseImage f) u)) a) V)
      (fun g h => pull f u i hi (c g h)) := by
  obtain ⟨y,b,hy,hb,e⟩ := d
  let m := mapMid (etaleInverseImage f) u
  let n := mapMid (etaleInverseImage f) (mapNext (etaleInverseImage f) u)
  refine ⟨pull f n i hi y,fun g => pull f m i hi (b g),?_,fun g => ?_,fun g h => ?_⟩
  · rw [← pull_map f n _ (last A) (last B) (mapNext_comm _ (mapNext _ u)),hy,pull_value]
  · rw [← pull_map f m n (step A) (step B) (mapStep f u),hb,map_sub,
      pull_nat f n i hi i hi (r g) (s g) (eq g)]
  · rw [← pull_map f u m (Injective.ι A) (Injective.ι B) (mapMid_comm _ u),e,map_sub,map_add,
      pull_nat f m i hi i hi (r g) (s g) (eq g)]

end
end ConjectureE.SheafLift
