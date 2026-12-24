import ConjectureE.BrauerGeometry.ProductBetti

/-! # Low Kummer cohomology on products with vanishing first cohomology

Both factors can vary. In particular they can be different conjugates of
a variety. Vanishing of first Kummer cohomology of one factor suffices,
without a hypothesis on nonabelian étale covers.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Weil.Kummer
open SheafLift SheafLift.RootTrace Infinitesimal
open BrauerGeometry.Ordered ProjectiveSpace ComplexPoints Topology TopologicalSpace
open GeometricCohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic
open GeometricCohomology.Node.Cohomology (Singular restrict restrict_comp restrict_id)
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000
set_option maxRecDepth 3500

variable {k : Type} [Field k] (e : k →+* ℂ) {X Y : Scheme.{0}}
    (p : X ⟶ space k) (q : Y ⟶ space k)

local notation "s" => pullback.fst p q ≫ p

def coordinates : pointsAt e (s) ⟶ Topological.pair (pointsAt e p) (pointsAt e q) :=
  TopCat.ofHom ⟨fun z => (send e (pullback.fst p q) rfl z,
      send e (pullback.snd p q) pullback.condition.symm z),
    (send e (pullback.fst p q) rfl).hom.continuous.prodMk
      (send e (pullback.snd p q) pullback.condition.symm).hom.continuous⟩

theorem coordinates_bijective : Function.Bijective (coordinates e p q) := by
  constructor
  · intro z w h
    apply forget_injective e (s)
    apply pullback.hom_ext
    · rw [← forget_send e _ rfl,← forget_send e _ rfl]
      exact congrArg (fun u => BrauerGeometry.Ordered.forget e p u.1) h
    · rw [← forget_send e _ pullback.condition.symm,← forget_send e _ pullback.condition.symm]
      exact congrArg (fun u => BrauerGeometry.Ordered.forget e q u.2) h
  rintro ⟨x,y⟩
  let a := pullback.lift (BrauerGeometry.Ordered.forget e p x) (BrauerGeometry.Ordered.forget e q y)
    ((forget_over e p x).trans (forget_over e q y).symm)
  obtain ⟨z,hz⟩ := forget_onto e (s) a (by rw [pullback.lift_fst_assoc,forget_over])
  refine ⟨z,Prod.ext (forget_injective e p ?_) (forget_injective e q ?_)⟩
  · change BrauerGeometry.Ordered.forget e p (send e (pullback.fst p q) rfl z) = _
    rw [forget_send,hz,pullback.lift_fst]
  · change BrauerGeometry.Ordered.forget e q (send e (pullback.snd p q) pullback.condition.symm z) = _
    rw [forget_send,hz,pullback.lift_snd]

theorem coordinates_homeo (hp : Variety p) (hq : Variety q) (hs : Variety (s)) :
    IsHomeomorph (coordinates e p q) := by
  obtain ⟨_,i,_,hi⟩ := (variety_extension (s) hs (spec e)).projective
  obtain ⟨_,j,_,hj⟩ := (variety_extension p hp (spec e)).projective
  obtain ⟨_,l,_,hl⟩ := (variety_extension q hq (spec e)).projective
  haveI : CompactSpace (pointsAt e (s)) := GeometricCohomology.Lefschetz.Analytic.compact i hi
  haveI : T2Space (pointsAt e p) := GeometricCohomology.Lefschetz.Analytic.hausdorff j hj
  haveI : T2Space (pointsAt e q) := GeometricCohomology.Lefschetz.Analytic.hausdorff l hl
  haveI : T2Space (Topological.pair (pointsAt e p) (pointsAt e q)) :=
    inferInstanceAs (T2Space (pointsAt e p × pointsAt e q))
  exact isHomeomorph_iff_continuous_bijective.mpr
    ⟨(coordinates e p q).hom.continuous,coordinates_bijective e p q⟩

variable [CharZero k] [IsAlgClosed k] {n r : ℕ}

include e in
theorem pair_sum (hp : Variety p) (hq : Variety q) (hs : Variety (s))
    (hn : 0 < n) (hr : 0 < r) (hr' : r ≤ 2) (hy : Subsingleton (H Y n 1))
    (u : H (pullback p q) n r) :
    ∃ (a : H X n r) (b : H Y n r),
      rootsPullback (pullback.fst p q) n r a + rootsPullback (pullback.snd p q) n r b = u := by
  haveI := hp.smooth
  haveI := hp.proper p
  haveI := hq.smooth
  haveI := hq.proper q
  haveI := hs.smooth
  haveI := hs.proper (s)
  have hc := variety_extension p hp (spec e)
  have hd := variety_extension q hq (spec e)
  haveI := hc.integral _
  haveI := hd.integral _
  haveI : PathConnectedSpace (pointsAt e p) := Connected.path_connected (cc e p)
  haveI : PathConnectedSpace (pointsAt e q) := Connected.path_connected (cc e q)
  obtain ⟨m,hm⟩ := SmoothDimension.global_dimension (cc e p)
  haveI : StronglyLocallyContractibleSpace (pointsAt e p) := Connected.smooth_contractible _ m
  haveI : NeZero n := ⟨hn.ne'⟩
  have hz : Subsingleton (Singular (pointsAt e q) (ZMod n) 1) :=
    (betti_iso e q (n := n) (by decide : 0 < 1) (by decide)).2.subsingleton
  let E := (coordinates_homeo e p q hp hq hs).homeomorph _
  let f := coordinates e p q
  let g : Topological.pair (pointsAt e p) (pointsAt e q) ⟶ pointsAt e (s) :=
    TopCat.ofHom ⟨E.symm,E.symm.continuous⟩
  have fg : f ≫ g = 𝟙 _ := TopCat.ext fun z => E.symm_apply_apply z
  let x := Classical.arbitrary (pointsAt e p)
  let y := Classical.arbitrary (pointsAt e q)
  let v := restrict g (ZMod n) r (betti e (s) n r u)
  have H := Topological.decomposition x y hz hr hr' v
  obtain ⟨a,ha⟩ := (betti_iso e p (n := n) hr hr').2 (restrict (Topological.horiz _ y) _ _ v)
  obtain ⟨b,hb⟩ := (betti_iso e q (n := n) hr hr').2 (restrict (Topological.vert x _) _ _ v)
  refine ⟨a,b,(betti_iso e (s) hr hr').1 ?_⟩
  rw [map_add,betti_pull e _ rfl,betti_pull e _ pullback.condition.symm,ha,hb]
  have z := congrArg (restrict f (ZMod n) r) H.symm
  rw [map_add,← restrict_comp f (Topological.left ..),← restrict_comp f (Topological.right ..)] at z
  refine z.trans ?_
  unfold v
  rw [← restrict_comp,fg,restrict_id]

end
end ConjectureE.Transfer.Weil.Kummer
