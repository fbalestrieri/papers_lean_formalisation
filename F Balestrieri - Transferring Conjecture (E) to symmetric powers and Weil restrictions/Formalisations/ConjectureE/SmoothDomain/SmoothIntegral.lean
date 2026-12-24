import ConjectureE.SmoothDomain.SmoothStalks
import ConjectureEGeometry.AuxiliaryProductGeometry

/-! # Smoothness and geometric connectedness imply geometric integrality -/

open TopologicalSpace AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct
namespace ConjectureE.SmoothDomain
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y : Scheme.{0}}

/-- Every component through a point with integral local ring is
the closure of the set of its generizations. -/
theorem component_at (x : X) [IsDomain (X.presheaf.stalk x)]
    {C : Set X} (hc : C ∈ irreducibleComponents X) (hx : x ∈ C) :
    C = closure (Set.range (X.fromSpecStalk x)) := by
  have hg := hc.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hc)
  have le : C ⊆ closure (Set.range (X.fromSpecStalk x)) := by
    conv_lhs => rw [← hg.def]
    apply closure_mono
    rw [Set.singleton_subset_iff,Scheme.range_fromSpecStalk]
    exact hg.specializes hx
  have hr : IsIrreducible (Set.range (X.fromSpecStalk x)) := by
    rw [← Set.image_univ]
    exact ((irreducibleSpace_def _).mp inferInstance).image _
      (X.fromSpecStalk x).continuous.continuousOn
  exact le.antisymm (hc.2 hr.closure le)

theorem component_clopen [NoetherianSpace X] [∀ x : X, IsDomain (X.presheaf.stalk x)]
    {C : Set X} (hc : C ∈ irreducibleComponents X) : IsClopen C := by
  refine ⟨isClosed_of_mem_irreducibleComponents _ hc, isClosed_compl_iff.mp ?_⟩
  have eq : Cᶜ = ⋃ D ∈ irreducibleComponents X \ {C}, D := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_diff,Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x,
        fun h => hx (h ▸ mem_irreducibleComponent)⟩, mem_irreducibleComponent⟩
    · rintro ⟨D,⟨hd,hne⟩,hx⟩ hy
      exact hne ((component_at x hd hx).trans (component_at x hc hy).symm)
  rw [eq]
  exact NoetherianSpace.finite_irreducibleComponents.diff.isClosed_biUnion fun D hD =>
    isClosed_of_mem_irreducibleComponents D hD.1

theorem irreducible_of_stalks [ConnectedSpace X] [NoetherianSpace X]
    [∀ x : X, IsDomain (X.presheaf.stalk x)] : IrreducibleSpace X := by
  obtain ⟨x⟩ := ‹ConnectedSpace X›.toNonempty
  have hc := irreducibleComponent_mem_irreducibleComponents x
  have e := (component_clopen hc).eq_univ hc.1.nonempty
  rw [irreducibleSpace_def, Set.top_eq_univ, ← e]
  exact hc.1

theorem integral {k : Type} [Field k] [IsAlgClosed k]
    (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [ConnectedSpace X] :
    IsIntegral X := by
  haveI : ∀ x : X, IsDomain (X.presheaf.stalk x) := stalk_domain p
  haveI : IsNoetherian X := (AlgebraicGeometry.isNoetherian_iff _).mpr
    ⟨LocallyOfFiniteType.isLocallyNoetherian p,QuasiCompact.compactSpace_of_compactSpace p⟩
  exact (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr
    ⟨irreducible_of_stalks, reduced p⟩

local instance : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{0}) IsIntegral :=
  ⟨fun e h => @IsIntegral.of_isIso _ _ h e.hom _⟩

theorem geometric_of_closed_fibres (p : X ⟶ Y) [Smooth p] [QuasiCompact p]
    (h : ∀ (F : Type) [Field F] [IsAlgClosed F] (t : Spec (.of F) ⟶ Y),
      ConnectedSpace ↥(pullback p t : Scheme.{0})) : GeometricallyIntegral p := by
  constructor
  apply (geometrically_iff_of_isClosedUnderIsomorphisms (P := IsIntegral)).mpr
  intro F _ t
  let L := AlgebraicClosure F
  let b := Spec.map (CommRingCat.ofHom (algebraMap F L))
  haveI := h L (b ≫ t)
  haveI := integral (pullback.snd p (b ≫ t))
  have S := (IsPullback.of_hasPullback (pullback.snd p t) b).paste_horiz
    (IsPullback.of_hasPullback p t)
  haveI : IsIntegral (pullback (pullback.snd p t) b) := IsIntegral.of_isIso S.isoPullback.inv
  haveI : Surjective b := ⟨fun y => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ y⟩⟩
  exact integral_of_flat_surjective (pullback.fst (pullback.snd p t) b)

end
end ConjectureE.SmoothDomain
