import ConjectureE.BrauerGeometry.ProductBetti

/-! # Kummer classes on the ordered configuration space -/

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
namespace Product
variable [Fintype ι] [IsAlgClosed k] [CharZero k]
    (e : k →+* ℂ) (h : Product p s π) (hs : Variety s) (hp : Variety p)
    {j : U ⟶ T} [IsOpenImmersion j] (hj : Distinct j π)
    (dim : 2 ≤ topologicalKrullDim X)

include hs hp hj dim e h

/-- Both restriction from the ordered power and the decomposition
into the individual factors hold in degrees one and two. -/
theorem sum_iso (hn : 0 < n) (hr : 0 < r) (hr' : r ≤ 2) (hz : Subsingleton (H X n 1)) :
    Function.Bijective (fun a : ι → H X n r =>
      ∑ i, rootsPullback (j ≫ π i) n r (a i)) := by
  haveI := hs.smooth
  haveI := hs.proper s
  haveI := hp.smooth
  haveI := hp.proper p
  haveI : IsNoetherian T :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian s
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace s }
  haveI : NeZero n := ⟨hn.ne'⟩
  have hb : Function.Bijective (fun a : ι → H X n r => fun i => betti e p n r (a i)) := by
    have H := betti_iso e p (n := n) hr hr'
    refine ⟨fun a b z => funext (fun i => H.1 (congrFun z i)),?_⟩
    intro u
    choose a ha using fun i => H.2 (u i)
    exact ⟨a,funext ha⟩
  refine DivisionTheory.left_of_square hb (betti_iso e (j ≫ s) hr hr')
    (h.singular e hs hp hj dim hr hr' hz) ?_
  intro a
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.orderedMap_proj,betti_pull e (j ≫ π i) (s := j ≫ s) (by rw [Category.assoc,h.over])]

theorem first (hn : 0 < n) (hz : ∀ l : ℕ, 0 < l → Subsingleton (H X l 1)) :
    Subsingleton (H U n 1) := by
  haveI := hz n hn
  exact (h.sum_iso e hs hp hj dim hn (by decide : 0 < 1) (by decide) (hz n hn)).2.subsingleton

theorem second (hn : 0 < n) (hz : ∀ l : ℕ, 0 < l → Subsingleton (H X l 1)) :
    Function.Bijective (fun a : ι → H X n 2 =>
      ∑ i, rootsPullback (j ≫ π i) n 2 (a i)) :=
  h.sum_iso e hs hp hj dim hn (by decide) le_rfl (hz n hn)

end Product

end
end ConjectureE.BrauerGeometry.Ordered
