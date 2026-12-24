import ConjectureE.BrauerGeometry.FibreCommon
import ConjectureE.BrauerGeometry.WeightIndependent

/-! # Parallel arrows over a geometric point differ locally by inertia -/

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
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {F L K M : Type} [Field F] [Field L] [Field K] [Field M]
    [Algebra F L] [Algebra F K] [Algebra F M]
    {y : space F ⟶ X} {z : Representative X n} {A : Trivialization y z}

variable {P Q : Point A L}

/-- After a further refinement through the same geometric point, both
the base homomorphisms and the underlying twisted probes agree. -/
theorem equalize_base [IsAlgClosed L] (f g : Arrow P Q) :
    ∃ (T : Point A L) (v : Arrow Q T),
      (f.comp v).g.base = (g.comp v).g.base ∧
      (f.comp v).g.twist.base = (g.comp v).g.twist.base := by
  let i := spec f.g.base.hom
  let j := spec g.g.base.hom
  have he : i ≫ P.C.U.map = j ≫ P.C.U.map :=
    f.g.base.comm.trans g.g.base.comm.symm
  have hm : spec Q.r ≫ i = spec Q.r ≫ j := by
    unfold i j
    rw [spec_comp,spec_comp,f.eqn,g.eqn]
  obtain ⟨R,s,hs,eq,hw⟩ :=
    Refine.equalize P.C.U.map i j he (spec Q.r) hm (IsLocalRing.closedPoint L)
  let U : Probe (space F) := ⟨R,s ≫ Q.C.U.map⟩
  let r : Q.C.U.R →+* U.R := (Spec.preimage s).hom
  have hr : spec r = s := Spec.map_preimage _
  let a : Q.C.U.Map U := ⟨r,by rw [hr]⟩
  let b := Weight.Map.restrict Q.C a
  have hbase : (f.g.comp b).base = (g.g.comp b).base := by
    apply Probe.Map.ext
    apply spec_eq
    change spec (r.comp f.g.base.hom) = spec (r.comp g.g.base.hom)
    rw [← spec_comp,← spec_comp,hr]
    exact eq
  obtain ⟨U',c,w,hc,ht⟩ :=
    Refine.compare_arrows (f.g.comp b) (g.g.comp b) hbase hw.choose
  obtain ⟨E,d,t,hd,⟨tag⟩⟩ := A.cover U' w
  let e := b.comp (c.comp d)
  have he' : spec Q.r (IsLocalRing.closedPoint L) ∈ Set.range (spec e.base.hom) := by
    refine ⟨t,?_⟩
    change spec ((d.base.hom.comp c.base.hom).comp r) t = _
    rw [← spec_comp,← spec_comp,hr,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hd,hc]
    exact hw.choose_spec
  haveI : Etale (spec e.base.hom) := etale_site e.base.site
  obtain ⟨x,hx⟩ := lift_geometric _ _ he'
  let u : E.U.R →+* L := (Spec.preimage x).hom
  have hu : spec u = x := Spec.map_preimage _
  have hx' : u.comp e.base.hom = Q.r := spec_eq (by rw [← spec_comp,hu,hx])
  have ho : spec u ≫ E.U.map = toBase F L := by
    rw [← e.base.comm,← Category.assoc,spec_comp,hx',Q.hr]
  refine ⟨⟨E,tag,u,ho⟩,⟨e,hx'⟩,?_,?_⟩
  · exact congrArg (fun l => Probe.Map.thenMap l (c.comp d).base) hbase
  · exact congrArg (fun l => Probe.Map.thenMap l d.twist.base) ht

theorem adjust_eq {C D : Chart y z} (f g : Weight.Map C D)
    (hb : f.base = g.base) (ht : f.twist.base = g.twist.base) :
    ∃ u : Sec (μ X n) D.a.P.test, f.adjust u = g := by
  obtain ⟨u,hu,_⟩ := Twist.Arrow.difference f.twist g.twist ht
  refine ⟨u,?_⟩
  cases f
  cases g
  simp only [Weight.Map.adjust] at hu hb ⊢
  congr

theorem equalize [IsAlgClosed L] (f g : Arrow P Q) :
    ∃ (T : Point A L) (v : Arrow Q T) (u : Sec (μ X n) T.C.a.P.test),
      (f.comp v).adjust u = g.comp v := by
  obtain ⟨T,v,hv,ht⟩ := equalize_base f g
  obtain ⟨u,hu⟩ := adjust_eq _ _ hv ht
  exact ⟨T,v,u,Arrow.ext hu⟩

end
end ConjectureE.Gabber.Twist.Weight.Fibre
