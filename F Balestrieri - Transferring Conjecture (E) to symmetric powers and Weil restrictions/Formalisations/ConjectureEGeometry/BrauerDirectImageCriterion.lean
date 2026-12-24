import ConjectureEGeometry.BrauerSheafNorm

/-! # A local lifting criterion for exact étale direct image

Direct image is left exact by adjunction. For abelian sheaves, the remaining
condition for exactness is that locally surjective maps are taken to locally
surjective maps in the target étale topology.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
local instance : (etaleDirectImage f).IsRightAdjoint := (etaleAdj f).isRightAdjoint
local instance : (etaleDirectImage f).Additive := Functor.additive_of_preserves_binary_products _

theorem directImage_exact_of_preservesEpis
    (epi : ∀ {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (a : F ⟶ G) [Epi a],
      Epi ((etaleDirectImage f).map a)) : PreservesFiniteColimits (etaleDirectImage f) := by
  let D := etaleDirectImage f
  apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi D).mpr
  intro S h
  have hh : PreservesFiniteLimits D ↔ ∀ (S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})),
      S.ShortExact → (S.map D).Exact ∧ Mono (D.map S.f) :=
    (Functor.preservesFiniteLimits_tfae D).out 3 0
  have left := hh.mp inferInstance S h
  letI := h.epi_g
  exact ⟨left.1,epi _⟩

end
end ConjectureEGeometry.EtaleBrauer
