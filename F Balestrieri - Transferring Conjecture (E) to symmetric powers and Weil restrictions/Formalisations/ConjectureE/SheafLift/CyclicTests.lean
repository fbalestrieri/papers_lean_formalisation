import ConjectureE.SheafLift.CyclicLift
import ConjectureE.SheafLift.RootSections

/-! # Cyclic tests for vanishing of pulled-back Kummer classes -/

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

variable {X Y : Scheme.{0}} {T V : X.Etale} {W : Y.Etale} {n : ℕ}
    {G : Type} [Group G] [Finite G] {r : G → (W ⟶ W)} {i : W ⟶ Brauer.topTest Y}

theorem nsmul_root_section (a : Sec (rootsOfUnity X n) T) : n • a = 0 := by
  apply atTest_injective (kummerInclusion X n) T
  rw [map_nsmul,map_zero]
  exact (root_iff n T _).mp ⟨_,rfl⟩

/-- A diagram of two étale tests carries a lift of a cohomology class
and a lift of the difference of the two restrictions. -/
structure Difference (a : integers X ⟶ two (rootsOfUnity X n)) (T V : X.Etale) where
  l : V ⟶ T
  r : V ⟶ T
  y : Sec (one (rootsOfUnity X n)) T
  b : Sec (mid (rootsOfUnity X n)) V
  hy : atTest (last (rootsOfUnity X n)) T y = value a T
  hb : atTest (step (rootsOfUnity X n)) V b = res _ r y - res _ l y

variable {a : integers X ⟶ two (rootsOfUnity X n)}

/-- In a cyclic cover of a point, a pair of conjugate lifts and a
compatible point on the difference test kill the pulled-back class. -/
theorem Difference.vanishes (D : Difference a T V) (p : Y ⟶ X)
    (t : Torsor i r) (g : G) (gen : ∀ h, h ∈ Subgroup.zpowers g)
    (d : ℕ) (ho : orderOf g = d*n)
    (j : W.left ⟶ T.left) (hj : j ≫ T.hom = W.hom ≫ p)
    (q : W.left ⟶ V.left) (hl : q ≫ D.l.left = j)
    (hr : q ≫ D.r.left = (r g).left ≫ j)
    (fix : (r (g^d)).left ≫ q = q) :
    rootsPullback p n 2 (classOf.{0} a) = 0 := by
  have hq : q ≫ V.hom = W.hom ≫ p := by
    rw [← MorphismProperty.Over.w D.l,← Category.assoc,hl,hj]
  have fj : (r (g^d)).left ≫ j = j := by
    rw [← hl,← Category.assoc,fix]
  let f := rootsMap n p (V := W) (T := T) j hj
  let e := rootsMap n p (V := W) (T := V) q hq
  have el : e.Square f D.l (𝟙 W) := rootsSquare n p q hq j hj _ _
    (by simpa using hl)
  have er : e.Square f D.r (r g) := rootsSquare n p q hq j hj _ _ hr
  have ej : f.Square f (𝟙 T) (r (g^d)) := rootsSquare n p j hj j hj _ _
    (by simpa using fj.symm)
  have eq : e.Square e (𝟙 V) (r (g^d)) := rootsSquare n p q hq q hq _ _
    (by simpa using fix.symm)
  rw [roots_class,← cohom_value,cohom_vanish]
  apply t.cyclic_lift g gen (f.first D.y) (e.zero D.b) _ _ d n ho
  · rw [← ej.first,res_id]
  · rw [← eq.zero,res_id]
  · exact nsmul_root_section
  · rw [← f.last_comm,D.hy,res_value]
    exact pull_value p (rootsSecond n p) a j hj
  · rw [← e.step_comm,D.hb,map_sub,er.first,el.first,res_id]

def Difference.pair (D : Difference a T V) : V.left ⟶ pullback T.hom T.hom :=
  pullback.lift D.l.left D.r.left
    ((MorphismProperty.Over.w D.l).trans (MorphismProperty.Over.w D.r).symm)

theorem Difference.pair_fst (D : Difference a T V) :
    D.pair ≫ pullback.fst T.hom T.hom = D.l.left := pullback.lift_fst _ _ _

theorem Difference.pair_snd (D : Difference a T V) :
    D.pair ≫ pullback.snd T.hom T.hom = D.r.left := pullback.lift_snd _ _ _

/-- Two affine étale covers of finite presentation suffice for a fixed class. -/
theorem difference_exists [CompactSpace X] [QuasiSeparatedSpace X]
    (a : integers X ⟶ two (rootsOfUnity X n)) :
    ∃ (T V : X.Etale) (D : Difference a T V), IsAffine T.left ∧ IsAffine V.left ∧
      Surjective T.hom ∧ Etale D.pair ∧ Surjective D.pair := by
  let A := rootsOfUnity X n
  haveI : CompactSpace (Brauer.topTest X).left := inferInstanceAs (CompactSpace X)
  obtain ⟨T,t,y,aff,_,sur,hy⟩ :=
    sheafEpi_singleAffineCover (last A) (U := Brauer.topTest X) (value a _)
  have he : atTest (last A) T y = value a T := hy.trans (res_value a t)
  have ht : t.left = T.hom :=
    (Category.comp_id t.left).symm.trans (MorphismProperty.Over.w t)
  haveI : Etale T.hom := T.prop
  let P : X.Etale := MorphismProperty.Over.mk _
    (pullback.fst T.hom T.hom ≫ T.hom) (by infer_instance)
  let l : P ⟶ T := MorphismProperty.Over.homMk (pullback.fst _ _) rfl
  let r : P ⟶ T := MorphismProperty.Over.homMk (pullback.snd _ _) pullback.condition.symm
  haveI : CompactSpace T.left := by infer_instance
  haveI : QuasiCompact T.hom := (quasiCompact_iff_compactSpace (X := T.left) (Y := X) T.hom).mpr inferInstance
  haveI : CompactSpace P.left :=
    QuasiCompact.compactSpace_of_compactSpace (Y := T.left) (pullback.fst T.hom T.hom)
  obtain ⟨c,hc⟩ := exact_at (nextObj A) P (res _ r y - res _ l y) (by
    change atTest (last A) P (_ - _) = 0
    rw [map_sub,natural,natural,he,res_value,res_value,sub_self])
  obtain ⟨V,u,b,affV,et,su,hb⟩ := sheafEpi_singleAffineCover (proj A) (U := P) c
  have hd : atTest (step A) V b = res _ (u ≫ r) y - res _ (u ≫ l) y := by
    change atTest (proj A) V b = res _ u c at hb
    rw [step_apply,hb,natural,hc,map_sub,res_comp,res_comp]
  let D : Difference a T V := ⟨u ≫ l,u ≫ r,y,b,he,hd⟩
  have eq : D.pair = u.left := by
    apply pullback.hom_ext
    · exact D.pair_fst
    · exact D.pair_snd
  refine ⟨T,V,D,aff,affV,ht ▸ sur,?_,?_⟩
  · rw [eq]; exact et
  · rw [eq]; exact su

end
end ConjectureE.SheafLift
