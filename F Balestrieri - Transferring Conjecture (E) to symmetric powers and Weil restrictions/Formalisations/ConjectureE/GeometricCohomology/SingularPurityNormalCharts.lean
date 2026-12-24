import ConjectureE.GeometricCohomology.SingularPurityBox

/-! # Normal cohomology on product charts -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Purity

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}

open Cohomology Excision SingularSheaf
open scoped Simplicial
open Subdivision (SC deriv)
variable {n : ℕ} {Y B : TopCat.{0}}

open Filter Topology

open Metric
open scoped unitInterval
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {U V W : Opens X}

namespace Box

variable (b : Box U V E F)

def complement : slice E F ≃ₜ (V ⊓ U : Opens X) where
  toFun z := ⟨(b.chart z.val).val,(b.chart z.val).property,(b.condition z.val).mpr z.property⟩
  invFun x := ⟨b.chart.symm ⟨x.val,x.property.1⟩,(b.condition _).mp (by
    rw [b.chart.apply_symm_apply]; exact x.property.2)⟩
  left_inv z := Subtype.ext (b.chart.symm_apply_apply z.val)
  right_inv x := Subtype.ext (congrArg (fun z : V => z.val)
    (b.chart.apply_symm_apply ⟨x.val,x.property.1⟩))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def transverse : space ((V ⊓ U : Opens X) : Set X) ⟶ space (punct F) :=
  TopCat.ofHom ⟨b.complement.symm,b.complement.symm.continuous⟩ ≫ normal E F

omit [NormedSpace ℝ F] in
theorem transverse_bijective (K : Type) [Field K] (n : ℕ) :
    Function.Bijective (restrict b.transverse K n) := by
  let i : space ((V ⊓ U : Opens X) : Set X) ⟶ space (slice E F) :=
    TopCat.ofHom ⟨b.complement.symm,b.complement.symm.continuous⟩
  have he : ⇑(restrict b.transverse K n) =
      (homeoCoh (X := space (slice E F)) (Y := space ((V ⊓ U : Opens X) : Set X))
        b.complement K n) ∘ restrict (normal E F) K n :=
    funext (restrict_comp i (normal E F))
  rw [he]
  exact (LinearEquiv.bijective _).comp (normal_bijective E F K n)

include b in
theorem contractible : ContractibleSpace V := b.chart.contractibleSpace_iff.mp inferInstance

variable [FiniteDimensional ℝ F]

include b in
theorem connected (h : 1 < finrank ℝ F) : PathConnectedSpace (V ⊓ U : Opens X) := by
  haveI := slice_connected (E := E) h
  exact b.complement.surjective.pathConnectedSpace b.complement.continuous

include b in
theorem large (h : 4 ≤ finrank ℝ F) (K : Type) [Field K] : GoodPair U V K 3 := by
  haveI := b.contractible
  haveI := b.connected (by omega)
  apply contractible_pair
  intro n hn
  have he : Subsingleton (Singular (space (punct F)) K (n+1)) := by
    have hu : n ≤ 1 := by omega
    interval_cases n
    · exact punctured_one (by omega) K
    exact punctured_two h K
  exact (b.transverse_bijective K (n+1)).surjective.subsingleton

end Box
end Node.Purity

end
end ConjectureE.GeometricCohomology
