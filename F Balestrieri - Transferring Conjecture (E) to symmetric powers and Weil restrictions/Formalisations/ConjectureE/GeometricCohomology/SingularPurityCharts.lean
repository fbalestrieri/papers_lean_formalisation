import ConjectureE.GeometricCohomology.SingularPurityLocal
import ConjectureE.GeometricCohomology.Restriction.PuncturedThree
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Singular purity from local charts -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Purity

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}
    {F G H : X.Sheaf (ModuleCat.{0} K)} {x : X} {V W : Opens X}

open Cohomology Excision SingularSheaf
open scoped Simplicial
open Subdivision (SC deriv)
variable {n : ℕ} {Y B : TopCat.{0}}

open Filter Topology

open Extension Leray
variable {U T : Opens X}

abbrev includeOpen (U : Opens X) : space (U : Set X) ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

abbrev all (X : TopCat.{0}) : X ⟶ space ((⊤ : Opens X) : Set X) :=
  TopCat.ofHom ⟨fun x => ⟨x,True.intro⟩,continuous_id.subtype_mk _⟩

theorem GoodLocally.bijective [MetrizableSpace X] {m : ℕ} (h : GoodLocally U K m)
    (hn : n < m) : Function.Bijective (restrict (includeOpen U) K n) := by
  let i : U ≤ ⊤ := le_top
  have hp := h.pair ⊤
  have he : Function.Bijective (rho i K n) := by
    have H (V : Opens X) (j : V ≤ ⊤) (e : ⊤ ⊓ U = V) : Function.Bijective (rho j K n) := by
      subst V
      exact ⟨hp.1 _ hn.le,hp.2 _ hn⟩
    exact H U i (top_inf_eq _)
  have hc : restrict (includeOpen U) K n =
      (rho i K n).comp (restrict (includeOpen (⊤ : Opens X)) K n) := by
    apply LinearMap.ext
    intro z
    exact restrict_comp (incl i) (includeOpen (⊤ : Opens X)) z
  rw [hc]
  exact he.comp (Lefschetz.Support.restrict_bijective (includeOpen ⊤) (all X)
    (TopCat.Homotopy.refl _) (TopCat.Homotopy.refl _) K n)

theorem inside (h : V ≤ U) (K : Type) [Field K] (m : ℕ) : GoodPair U V K m := by
  have he (n : ℕ) : Function.Bijective (rho (part U V) K n) := by
    have H (W : Opens X) (i : W ≤ V) (e : W = V) : Function.Bijective (rho i K n) := by
      subst W
      exact Lefschetz.Support.restrict_bijective (incl i) (𝟙 _) (TopCat.Homotopy.refl _)
        (TopCat.Homotopy.refl _) K n
    exact H _ _ (inf_eq_left.mpr h)
  exact ⟨fun n _ => (he n).1,fun n _ => (he n).2⟩

theorem contractible_pair {m : ℕ} [ContractibleSpace V] [PathConnectedSpace (V ⊓ U : Opens X)]
    (h : ∀ n : ℕ, n+1 < m → Subsingleton (Singular (space ((V ⊓ U : Opens X) : Set X)) K (n+1))) :
    GoodPair U V K m := by
  have h₀ : Function.Bijective (rho (part U V) K 0) := by
    apply (Function.Bijective.of_comp_iff _ (Direct.constant_bijective (space (V : Set X)) K)).mp
    have he : rho (part U V) K 0 ∘ Direct.constant (space (V : Set X)) K =
        Direct.constant (space ((V ⊓ U : Opens X) : Set X)) K :=
      funext (Direct.restrict_constant (incl (part U V)))
    rw [he]
    exact Direct.constant_bijective _ _
  constructor
  · rintro (_|n) _
    · exact h₀.1
    haveI := contractible_zero (space (V : Set X)) K n
    exact Function.injective_of_subsingleton _
  rintro (_|n) hn
  · exact h₀.2
  haveI := h _ hn
  exact Function.surjective_to_subsingleton _

end Node.Purity

end
end ConjectureE.GeometricCohomology
