import ConjectureE.Ultra.AgreementLift
import ConjectureE.CurveMap.DiagonalAgreement

/-! # Agreement over pseudo-finite fields for simply connected varieties -/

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

theorem Linked.map {p : X ⟶ space k} [IsProper p] {x y : T ⟶ X}
    {q : S ⟶ space k} [IsProper q] {m : ℕ} (h : Linked p m x y)
    (i : X ⟶ S) (hi : i ≫ q = p) : Linked q m (x ≫ i) (y ≫ i) := by
  obtain ⟨W,a,b,ha,he,h,z,rfl,rfl⟩ := h
  exact ⟨W,a ≫ i,b ≫ i,by rw [Category.assoc,hi]; exact ha,
    by rw [Category.assoc,Category.assoc,hi,he],h.map i hi,z,(Category.assoc ..).symm,
      (Category.assoc ..).symm⟩

theorem PairFamily.linked {p : X ⟶ space k} [IsProper p] {m : ℕ} (W : PairFamily p m)
    {t : T ⟶ pullback p p} (z : T ⟶ W.T) (h : Linked (pairBase p) m t (z ≫ W.f)) :
    Linked p m (t ≫ pullback.fst p p) (t ≫ pullback.snd p p) := by
  have a := h.map (pullback.fst p p) (q := p) pullback.condition
  have b := h.map (pullback.snd p p) (q := p) rfl
  refine a.trans (Linked.trans ?_ b.symm)
  exact ⟨_,_,_,inferInstance,by rw [Category.assoc,Category.assoc,pullback.condition],W.agree,z,
    (Category.assoc ..).symm,(Category.assoc ..).symm⟩

theorem residue_of_diagonal [CharZero k] [Smooth p] [GeometricallyIntegral p]
    [IsIntegral X] [IsIntegral (pullback p p)]
    (hn : 0 < n) (hs : GeometricallySimplyConnected p)
    (H : EnoughDiagonal p n) (G : EnoughDiagonal (pairBase p) n) :
    ResidueAgreement p n := by
  obtain ⟨D,_⟩ := H (genericPoint X)
  obtain ⟨W,hw⟩ := PairFamily.exists_geometric p n G ⟨D.toPair⟩ hs
  intro F _ _ P x y e
  let t := pullback.lift x y e
  obtain ⟨z,hz⟩ := linked_lift (pairBase p) n (Plane.etale_agreement (pairBase p) n hn) P t W.f hw
  have h := W.linked z hz
  rwa [show t = pullback.lift x y e from rfl,pullback.lift_fst,pullback.lift_snd] at h

end
end ConjectureE.Ultra
