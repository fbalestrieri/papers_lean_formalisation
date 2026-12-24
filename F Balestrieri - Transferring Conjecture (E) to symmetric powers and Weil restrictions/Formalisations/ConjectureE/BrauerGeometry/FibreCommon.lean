import ConjectureE.BrauerGeometry.FibrePoints
import ConjectureE.BrauerGeometry.WeightCommon

/-! # Common tagged refinements over geometric points -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight.Fibre
open SheafLift SheafLift.RootTrace Infinitesimal ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 840000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n m : ℕ}
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {F L K M : Type} [Field F] [Field L] [Field K] [Field M]
    [Algebra F L] [Algebra F K] [Algebra F M]
    {y : space F ⟶ X} {z : Representative X n} {A : Trivialization y z}

/-- A geometric point lifts through a locally finite type morphism as
soon as its underlying point is in the image. -/
theorem lift_geometric [IsAlgClosed L] (p : Y ⟶ Z) [LocallyOfFiniteType p]
    (x : space L ⟶ Z) (h : x (IsLocalRing.closedPoint L) ∈ Set.range p) :
    ∃ a : space L ⟶ Y, a ≫ p = x := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,_,_⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback p x)
    y (IsLocalRing.closedPoint L) hy
  haveI : Nonempty (pullback p x : Scheme.{0}) := ⟨z⟩
  obtain ⟨t,ht⟩ := SpreadCover.field_point (pullback.snd p x) (𝟙 _)
  exact ⟨t ≫ pullback.fst p x,by
    rw [Category.assoc,pullback.condition,← Category.assoc,ht,Category.id_comp]⟩

theorem etale_site {U V : (space F).Etale} (i : U ⟶ V) : Etale i.left := by
  haveI := V.prop
  haveI := U.prop
  haveI : Etale (i.left ≫ V.hom) := by rw [MorphismProperty.Over.w]; exact U.prop
  exact Etale.of_comp _ V.hom

theorem spec_eq {R S : Type} [CommRing R] [CommRing S] {f g : R →+* S}
    (h : spec f = spec g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem common [IsAlgClosed L] (P Q : Point A L) :
    ∃ T : Point A L, Nonempty (Arrow P T) ∧ Nonempty (Arrow Q T) := by
  let a := P.C.U.map
  let b := Q.C.U.map
  let T : (space F).Etale :=
    MorphismProperty.Over.mk _ (pullback.fst a b ≫ a) (by unfold a b; infer_instance)
  let i : T ⟶ P.C.U.test := MorphismProperty.Over.homMk (pullback.fst a b) rfl
  let j : T ⟶ Q.C.U.test :=
    MorphismProperty.Over.homMk (pullback.snd a b) pullback.condition.symm
  let x : space L ⟶ T.left :=
    pullback.lift (spec P.r) (spec Q.r) (P.hr.trans Q.hr.symm)
  obtain ⟨D,s,v,g,h,w,hw,hg,hh⟩ := Refine.tagged A i j (x (IsLocalRing.closedPoint L))
  haveI := etale_site v
  obtain ⟨t,ht⟩ := lift_geometric v.left x ⟨w,hw⟩
  let r : D.U.R →+* L := (Spec.preimage t).hom
  have hr : spec r = t := Spec.map_preimage _
  have he : x ≫ T.hom = toBase F L := by
    change x ≫ pullback.fst a b ≫ a = _
    rw [← Category.assoc,pullback.lift_fst]
    exact P.hr
  have hs : spec r ≫ D.U.map = toBase F L := by
    rw [hr]
    change t ≫ D.U.test.hom = _
    rw [← MorphismProperty.Over.w v,← Category.assoc,ht,he]
  refine ⟨⟨D,s,r,hs⟩,⟨⟨g,?_⟩⟩,⟨⟨h,?_⟩⟩⟩
  · apply spec_eq
    rw [← spec_comp]
    change spec r ≫ g.base.site.left = _
    rw [hg,hr]
    change t ≫ v.left ≫ i.left = _
    rw [← Category.assoc,ht]
    exact pullback.lift_fst ..
  · apply spec_eq
    rw [← spec_comp]
    change spec r ≫ h.base.site.left = _
    rw [hh,hr]
    change t ≫ v.left ≫ j.left = _
    rw [← Category.assoc,ht]
    exact pullback.lift_snd ..

end
end ConjectureE.Gabber.Twist.Weight.Fibre
