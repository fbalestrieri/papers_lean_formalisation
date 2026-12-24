import ConjectureE.SheafLift.KummerDetection

/-! # Exactness in degree two under left exact direct image -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.LowDegree
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {C D : Type 1} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
    [EnoughInjectives D]
    (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    (adj : F ⊣ G) (B : D)

theorem left_exact : ((row B).map G).Exact :=
  (exact_row B).exact.map_of_mono_of_preservesKernel G (exact_row B).mono_f inferInstance

theorem pushed_exact [Epi (G.map (proj B))] : ((row B).map G).ShortExact where
  exact := left_exact G B
  mono_f := inferInstanceAs (Mono (G.map (Injective.ι B)))
  epi_g := inferInstanceAs (Epi (G.map (proj B)))

def truncated := ShortComplex.mk (G.map (Injective.ι B)) _ (cokernel.condition _)

omit [Abelian D] [G.Additive] in
theorem truncated_exact : (truncated G B).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := inferInstanceAs (Mono (G.map (Injective.ι B)))
  epi_g := inferInstanceAs (Epi (cokernel.π (G.map (Injective.ι B))))

def intoDirect : (truncated G B).X₃ ⟶ G.obj (nextObj B) :=
  cokernel.desc (G.map (Injective.ι B)) (G.map (proj B)) ((row B).map G).zero

instance intoDirect_mono : Mono (intoDirect G B) :=
  (left_exact G B).mono_cokernelDesc

omit [PreservesFiniteLimits G] in
@[reassoc] theorem intoDirect_comm : (truncated G B).g ≫ intoDirect G B = G.map (proj B) :=
  cokernel.π_desc ..

def fullCounit : ((row B).map G).map F ⟶ row B where
  τ₁ := adj.counit.app _
  τ₂ := adj.counit.app _
  τ₃ := adj.counit.app _
  comm₁₂ := (adj.counit.naturality _).symm
  comm₂₃ := (adj.counit.naturality _).symm

def reducedCounit : (truncated G B).map F ⟶ row B where
  τ₁ := adj.counit.app _
  τ₂ := adj.counit.app _
  τ₃ := (adj.homEquiv _ _).symm (intoDirect G B)
  comm₁₂ := (adj.counit.naturality _).symm
  comm₂₃ := by
    change adj.counit.app (mid B) ≫ proj B = F.map (truncated G B).g ≫ _
    rw [adj.homEquiv_counit,← F.map_comp_assoc,intoDirect_comm]
    exact (adj.counit.naturality _).symm

end
end ConjectureE.SheafLift.LowDegree
