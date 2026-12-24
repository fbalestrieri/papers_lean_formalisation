import ConjectureE.BrauerGeometry.ProductRealization

/-! # Betti cohomology on the ordered configuration open -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
namespace ConjectureE.BrauerGeometry.Ordered
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Infinitesimal EtaleScheme SheafLift
variable {k ι : Type} [Field k] {X V T U Y Z : Scheme.{0}}
    {p : X ⟶ space k} {s : T ⟶ space k} {π : ι → (T ⟶ X)}
    {t : space k ⟶ T} {x : space k ⟶ X}

open ProjectiveSpace ComplexPoints Topology TopologicalSpace
open GeometricCohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic
open GeometricCohomology.Node.Cohomology (Singular restrict)
open SheafLift.RootTrace
variable {n r : ℕ}

open EtaleBrauer
variable [Fintype ι] [IsAlgClosed k] [CharZero k] (e : k →+* ℂ)

def betti (p : X ⟶ space k) [Smooth p] [IsSeparated p] [QuasiCompact p] (n r : ℕ) [NeZero n] :
    H X n r →+ Singular (pointsAt e p) (ZMod n) r :=
  (Comparison.betti (cc e p) n r).comp (rootsPullback (down e p) n r)

theorem betti_iso (p : X ⟶ space k) [Smooth p] [IsSeparated p] [QuasiCompact p]
    [NeZero n] (hr : 0 < r) (hr' : r ≤ 2) : Function.Bijective (betti e p n r) :=
  (ComparisonTheory.betti_iso (cc e p) n r hr').comp
    (DivisionTheory.complex_low (IsPullback.of_hasPullback p (spec e)) (NeZero.pos n) hr hr')

omit [IsAlgClosed k] [CharZero k] in
theorem betti_pull [Smooth p] [IsSeparated p] [QuasiCompact p] [Smooth s] [IsSeparated s]
    [QuasiCompact s] [NeZero n] (f : T ⟶ X) (hf : f ≫ p = s) (a : H X n r) :
    betti e s n r (rootsPullback f n r a) = restrict (send e f hf) (ZMod n) r (betti e p n r a) := by
  rw [betti,betti,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,← AddMonoidHom.comp_apply (rootsPullback (down e s) n r) (rootsPullback f n r),
    ← rootsPullback_comp,← extend_down e f hf,rootsPullback_comp,AddMonoidHom.comp_apply,
    Comparison.betti_pull _ (extend_over e f hf)]

namespace Product
variable (h : Product p s π) (hs : Variety s) (hp : Variety p)
    {j : U ⟶ T} [IsOpenImmersion j] (hj : Distinct j π)

include hs hp hj in
theorem singular (dim : 2 ≤ topologicalKrullDim X) [NeZero n] (hr : 0 < r) (hr' : r ≤ 2)
    (hz : Subsingleton (H X n 1)) :
    Function.Bijective (fun u : ι → Singular (pointsAt e p) (ZMod n) r =>
      ∑ i, restrict (h.orderedMap e j ≫ Topological.proj (pointsAt e p) i) (ZMod n) r (u i)) := by
  haveI := hp.integral p
  haveI := hp.smooth
  haveI := hp.proper p
  have hq := variety_extension p hp (spec e)
  have ht := variety_extension s hs (spec e)
  haveI := hq.integral _
  haveI := hq.smooth
  haveI := ht.integral _
  haveI := ht.smooth
  obtain ⟨m,hm⟩ := SmoothDimension.global_dimension p
  have dm : 2 ≤ m := by
    rw [SmoothDimension.field_dimension (n := m) p] at dim
    exact_mod_cast dim
  haveI : SmoothOfRelativeDimension m (cc e p) :=
    SmoothDimension.dimension_on_pullback (IsPullback.of_hasPullback p (spec e)) hm
  obtain ⟨l,i,_,hi⟩ := hq.projective
  haveI := projective_metrizable l
  haveI : MetrizableSpace (pointsAt e p) := (closed_embedding_over i hi).isEmbedding.metrizableSpace
  haveI : PathConnectedSpace (pointsAt e p) := Connected.path_connected (cc e p)
  haveI : PathConnectedSpace (pointsAt e s) := Connected.path_connected (cc e s)
  obtain ⟨m',hm'⟩ := SmoothDimension.global_dimension (cc e s)
  haveI : StronglyLocallyContractibleSpace (pointsAt e s) := Connected.smooth_contractible _ m'
  let a := (h.coordinates_homeo e hs hp).homeomorph _
  haveI : PathConnectedSpace (ι → pointsAt e p) := a.surjective.pathConnectedSpace a.continuous
  haveI : StronglyLocallyContractibleSpace (ι → pointsAt e p) :=
    a.symm.isOpenEmbedding.stronglyLocallyContractibleSpace
  refine Topological.ordered (E := Fin m → ℂ) ?_ ?_ _
    (a.isOpenEmbedding.comp (send_open e j (p := s) rfl))
    (h.orderedMap_range e j hj) (NeZero.pos n) hr hr' ?_
  · simpa [Module.finrank_pi_fintype,Complex.finrank_real_complex] using
      (show 4 ≤ m * 2 by omega)
  · intro x
    obtain ⟨d,_,hx⟩ := smooth_coord (n := m) (p := cc e p) x
    exact ⟨d,hx⟩
  exact (betti_iso e p (n := n) (by decide : 0 < 1) (by decide)).2.subsingleton

end Product

end
end ConjectureE.BrauerGeometry.Ordered
