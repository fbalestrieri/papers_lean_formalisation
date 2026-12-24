import ConjectureE.BrauerGeometry.WeightEqualizer
import ConjectureE.BrauerGeometry.WeightCorrection

/-! # Independence of transition differences after shrinking étale probes -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight
open SheafLift SheafLift.RootTrace Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n : ℕ}
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

variable {C D E F : Chart f z} {T V W : Y.Etale}
namespace Refine

theorem compare_arrows (g h : Map C D) (e : g.base = h.base) (x : space D.U.R) :
    ∃ (E : Chart f z) (v : Map D E) (w : space E.U.R),
      spec v.base.hom w = x ∧ (g.comp v).twist.base = (h.comp v).twist.base := by
  have he : spec D.r ≫ spec g.twist.hom = spec D.r ≫ spec h.twist.hom := by
    rw [spec_comp,spec_comp,← g.eqn,← h.eqn,e]
  obtain ⟨R,s,hs,eq,hx⟩ := equalize C.a.P.map (spec g.twist.hom) (spec h.twist.hom)
    (g.twist.base.comm.trans h.twist.base.comm.symm) (spec D.r) he x
  let P : Probe X := ⟨R,s ≫ D.a.P.map⟩
  let r : D.a.R →+* P.R := (Spec.preimage s).hom
  have hr : spec r = s := Spec.map_preimage _
  let m : D.a.P.Map P := ⟨r,by rw [hr]⟩
  obtain ⟨U,i,l,w,hw,hl,hi⟩ :=
    above (T := D.U.test) D.a.P.map (spec D.r) D.comm (D.a.along m) s rfl x hx
  let E : Chart f z := ⟨U,D.a.along m,l,hl⟩
  obtain ⟨v,hv,ht⟩ := map_of_square (C := D) (D := E) i (Arrow.along D.a m)
    (by change i.left ≫ _ = spec l ≫ spec r;rw [hr,hi])
  have ht' : v.twist.base = m := congrArg Arrow.base ht
  refine ⟨E,v,w,?_,?_⟩
  · change v.base.site.left w = x
    rw [hv,hw]
  change g.twist.base.thenMap v.twist.base = h.twist.base.thenMap v.twist.base
  rw [ht']
  apply Probe.Map.ext
  rw [← hr,spec_comp,spec_comp] at eq
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective eq)

end Refine

namespace Trivialization
variable (L : Trivialization f z)

theorem correction_same (s : L.Tag C) (t : L.Tag D) (g h : Map C D)
    (e : g.base.site = h.base.site) :
    L.correction s t g = L.correction s t h := by
  have eq := Refine.site_injective e
  apply eq_locally
  intro x
  obtain ⟨E,v,w,hw,hv⟩ := Refine.compare_arrows g h eq x
  obtain ⟨F,u,y,hy,⟨a⟩⟩ := L.cover E w
  let r := v.comp u
  refine ⟨_,r.base.site,y,(congrArg (spec v.base.hom) hy).trans hw,?_⟩
  have he : (g.comp r).twist.base = (h.comp r).twist.base :=
    congrArg (fun l => Probe.Map.thenMap l u.twist.base) hv
  have hc := L.correction_eq s a (g.comp r) (h.comp r)
    (congrArg (fun l => Probe.Map.thenMap l r.base) eq) he
  rw [L.correction_comp s t a,L.correction_comp s t a,add_left_inj] at hc
  exact hc

end Trivialization

end
end ConjectureE.Gabber.Twist.Weight
