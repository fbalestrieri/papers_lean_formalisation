import ConjectureE.ComparisonTheory.TransferBranched
import ConjectureE.ComparisonTheory.GodementComparison

/-! # A splitting relation in singular cohomology for finite branched covers -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Godement

open Topology Filter

open CategoryTheory Node Node.Cohomology System System.FiniteMap

variable {X Y T : TopCat.{0}} {Z ι : Type} [TopologicalSpace Z] [Fintype ι]
    [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
    [T2Space T] [ParacompactSpace T] [ContractibleSpace Y]
    {j : Z → Y} {π : X → Y}

theorem transfer_zero (h : FiniteMap π) (l : RegularLocus π j)
    (hx : LocallyContractibleSpace X) (hy : LocallyContractibleSpace Y)
    (ht : LocallyContractibleSpace T)
    (g : T ⟶ Y) (f : ι → (T ⟶ X))
    (e : ∀ i z, π (f i z) = g z) (hj : ∀ z, g z ∈ Set.range j)
    (hb : ∀ z, Function.Bijective (fun i => (⟨f i z,e i z⟩ : Fibre π (g z))))
    {K : Type} [CommRing K] {n : ℕ} (hn : 0 < n) (s : Singular X K n) :
    ∑ i, restrict (f i) K n s = 0 := by
  obtain ⟨u,rfl⟩ := (Co.singularEquiv hx n K).surjective s
  have H := h.trace_split l K g.hom.continuous (fun i => (f i).hom.continuous)
    e hj hb n u
  have hz : (trace h l K).map h n u = 0 := by
    apply (Co.singularEquiv hy n K).injective
    haveI : Subsingleton (Singular Y K n) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact contractible_zero Y K k
    exact Subsingleton.elim _ _
  rw [hz,map_zero] at H
  have he := congrArg (Co.singularEquiv ht n K) H.symm
  rw [map_sum,map_zero] at he
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
  exact (Co.natural hx ht (f i) (RingHom.id _) n u).symm

end Godement
end
end ConjectureE.GeometricCohomology
