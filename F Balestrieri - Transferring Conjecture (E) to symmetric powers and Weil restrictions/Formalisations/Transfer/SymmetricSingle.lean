import Transfer.SymmetricPurity
import Transfer.SymmetricSimple
import ConjectureE.BrauerGeometry.TraceTupleDescent

/-! First geometric Kummer vanishing on any marked model. The singleton
configuration is included, without applying the simple connectedness
argument for higher symmetric powers to it. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.Symmetric

open Infinitesimal SheafLift BrauerGeometry.Trace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k : Type} [Field k]
open RootTrace Purity TopologicalSpace BrauerGeometry.Trace.Configuration Third Divisor ChowFiniteOrder
open ProjectiveQuotient GeometricModels NumberField
attribute [local instance] MvPolynomial.gradedAlgebra

section Single
variable {V : Scheme.{0}} {p : X ⟶ space k} {s : V ⟶ space k}
  (D : ConjectureE.Symmetric.Ordered p s (Fin 1))

theorem single_projection : IsIso (D.π 0) := by
  let r := D.product.lift p (fun _ => 𝟙 X) (fun _ => Category.id_comp _)
  have he (a : Fin 1) : r ≫ D.π a = 𝟙 X := D.product.lift_proj _ _ _ a
  refine ⟨r, D.product.ext ?_ ?_, he 0⟩
  · rw [Category.id_comp, Category.assoc, show r ≫ D.b = p from D.product.lift_over ..,
      D.product.over]
  · intro j
    rw [Category.assoc, he, Category.comp_id, Category.id_comp, Subsingleton.elim j 0]

theorem single_configuration [CharZero k] [Smooth s] [IsSeparated s] : IsIso D.q := by
  obtain ⟨r, hr, _⟩ := descend_on_fields s (D.q ≫ s) D.q (𝟙 D.U) (Category.id_comp _)
    (fun L _ a b h => by
      obtain ⟨σ, he⟩ := D.transitive a b h
      rw [Subsingleton.elim σ 1, D.action_one, Category.comp_id] at he
      rw [he])
  haveI : Flat D.q := (Etale.iff_flat_and_formallyUnramified.mp inferInstance).1
  refine ⟨r, hr, (cancel_epi D.q).mp ?_⟩
  rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]

end Single

variable [NumberField k] {σ : Type} {p : X ⟶ space k} [IsProper p]
  {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
  {m : ℕ} {l : Fin m}

theorem first_marked (M : MarkedResolution p i l) (hp : Variety p)
    (van : FirstZeros p) (hw : Nonempty (globalConfiguration p (i := i) (Fin m)).toScheme) :
    FirstZeros M.s := by
  by_cases hm : 2 ≤ m
  · exact first_multi M hp van hm hw
  have hm' : m = 1 := by have := l.isLt; omega
  subst m
  let D := ConjectureE.Symmetric.Atlas.system p M hp hw
  have hs : Smooth (configurationStructure p (i := i) (Fin 1)) := by
    haveI := M.variety.smooth
    rw [← M.ho]
    infer_instance
  have ht : IsSeparated (configurationStructure p (i := i) (Fin 1)) := by
    rw [← M.ho]
    infer_instance
  haveI := single_projection D
  haveI := single_configuration D
  haveI : Nonempty D.U := ⟨(D.q.surjective hw.some).choose⟩
  refine first_birational p hp van (D.j ≫ D.π 0) M.s M.variety (D.q ≫ M.o) ?_
  rw [Category.assoc, M.ho, D.over, Category.assoc, D.product.over]

end
end ConjectureE.Transfer.Symmetric
