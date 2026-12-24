import ConjectureE.GeometricCohomology.Restriction.Potential
import Mathlib.Topology.Homotopy.Lifting

/-! # Singular detection of Čech differences along a covering -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology
open Node.Cohomology Node.Excision Node.Subdivision Lefschetz.Weak Lefschetz.Support
open scoped Simplicial
namespace Descent
variable {K : Type} [CommRing K] {X Y : TopCat.{0}} {n : ℕ} {f : Y ⟶ X}

theorem lifts (hf : IsCoveringMap f) (hs : Function.Surjective f) :
    Function.Surjective (image (n := n) f) := by
  intro σ
  have he : (stdSimplex ℝ (Fin (n+1))).Nonempty := by
    exact ⟨(Classical.arbitrary (Domain n)).down.val, (Classical.arbitrary (Domain n)).down.property⟩
  haveI : LocPathConnectedSpace (Simplex n) := (convex_stdSimplex ℝ _).locPathConnectedSpace _
  haveI : ContractibleSpace (Simplex n) := (convex_stdSimplex ℝ _).contractibleSpace he
  let e : (Domain n) ≃ₜ Simplex n := Homeomorph.ulift
  haveI : LocPathConnectedSpace (Domain n) := e.isOpenEmbedding.locPathConnectedSpace
  haveI : ContractibleSpace (Domain n) := e.contractibleSpace_iff.mpr inferInstance
  let t := Classical.arbitrary (Domain n)
  obtain ⟨x,hx⟩ := hs (morph σ t)
  obtain ⟨s,⟨_,hs⟩,_⟩ := hf.existsUnique_continuousMap_lifts (morph σ).hom t x hx
  exact ⟨ULift.up (TopCat.ofHom s),sub_ext fun u => congrFun hs (ULift.up u)⟩

theorem injective_cut (hf : IsCoveringMap f) (hs : Function.Surjective f) :
    Function.Injective (cut f K n) := by
  intro u v huv
  apply simplex_ext (P := Sing X)
  intro σ
  obtain ⟨τ,rfl⟩ := lifts hf hs σ
  exact (cut_apply f u τ).symm.trans ((congrArg (fun w : SC Y K n => w (simplex (Sing Y) τ)) huv).trans (cut_apply f v τ))

end Descent

end
end ConjectureE.GeometricCohomology.Jet
