import ConjectureE.CurveMap.DiagonalAgreement

/-! # Agreement after a finite extension of the residue field -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open CurveMap ConjectureEGeometry.ChowFiniteOrder

variable {k : Type} [Field k] {X S T V : Scheme.{0}} (p : X ⟶ space k) [IsProper p] (n : ℕ)

variable {E : Type} [Field E] [CharZero E] (b : space E ⟶ space k)
    (x y : space E ⟶ X)

theorem agreement_open (h : EtaleAgreement p n) (hx : x ≫ p = b) :
    ∃ (V : Scheme.{0}) (a : V ⟶ pullback p b), Etale a ∧ Nonempty V ∧
      Linked p n (a ≫ pullback.snd p b ≫ x) (a ≫ pullback.fst p b) := by
  obtain ⟨T,v,hv,ha,w,hw⟩ := h E x
  let l := pullback.snd p b ≫ x
  let r := pullback.fst p b
  have he : l ≫ p = r ≫ p := by
    unfold l
    rw [Category.assoc,hx]
    exact pullback.condition.symm
  let j := pullback.lift l r he
  let a := pullback.snd v j
  let z := pullback.lift x (𝟙 _) (hx.trans (Category.id_comp _).symm)
  have e : w ≫ v = z ≫ j := by
    rw [hw]
    apply pullback.hom_ext <;>
      simp only [z,j,l,r,Category.assoc,pullback.lift_fst,pullback.lift_snd,
        pullback.lift_snd_assoc,Category.id_comp]
  let u := pullback.lift w z e
  refine ⟨_,a,inferInstance,⟨u (IsLocalRing.closedPoint E)⟩,T,_,_,?_,?_,ha,
    pullback.fst v j,?_,?_⟩
  · rw [Category.assoc]; infer_instance
  · rw [Category.assoc,Category.assoc,pullback.condition]
  · rw [← Category.assoc,pullback.condition,Category.assoc]
    exact congrArg (a ≫ ·) (pullback.lift_fst ..)
  rw [← Category.assoc,pullback.condition,Category.assoc]
  exact congrArg (a ≫ ·) (pullback.lift_snd ..)

theorem linked_finite [GeometricallyIntegral p] (h : EtaleAgreement p n)
    (hx : x ≫ p = b) (hy : y ≫ p = b) :
    ∃ (D : Type) (_ : Field D) (j : E →+* D), j.Finite ∧
      Linked p n (spec j ≫ x) (spec j ≫ y) := by
  obtain ⟨T,a,ha,⟨t⟩,A⟩ := agreement_open p n b x h hx
  obtain ⟨V,c,hc,⟨v⟩,C⟩ := agreement_open p n b y h hy
  let Y := pullback p b
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd p b)
  obtain ⟨u,_,hu⟩ := Flat.generalizingMap a
    (show genericPoint Y ⤳ a t from (genericPoint_spec Y).specializes trivial)
  obtain ⟨w,_,hw⟩ := Flat.generalizingMap c
    (show genericPoint Y ⤳ c v from (genericPoint_spec Y).specializes trivial)
  obtain ⟨s,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := c) u w
    (hu.trans hw.symm)
  let W := pullback a c
  let l := pullback.fst a c
  let r := pullback.snd a c
  let d := l ≫ a ≫ pullback.snd p b
  haveI := LocallyOfFiniteType.jacobsonSpace d
  obtain ⟨z,_,hz⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set W))
    ⟨s,trivial⟩ isOpen_univ.isLocallyClosed
  have e := A.pull l
  have f := C.pull r
  simp only [← Category.assoc] at e f
  rw [show r ≫ c = l ≫ a from pullback.condition.symm] at f
  have H := (e.trans f.symm).pull (W.fromSpecResidueField z)
  refine ⟨_,inferInstance,residueMap d z,residueMap_finite d ⟨z,hz⟩,?_⟩
  rw [residueMap,show spec (Spec.preimage (W.fromSpecResidueField z ≫ d)).hom = _ from
    Spec.map_preimage _]
  simpa only [d,Category.assoc] using H

end
end ConjectureE.Ultra
