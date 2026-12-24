import Transfer.ExtensionsRealisation

open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic ConjectureEGeometry.ZeroCycles.Localization
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 22000
set_option maxHeartbeats 220000

variable {F : Type} [Field F] [NumberField F] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of F)) [IsProper p]
    (L : Type) [Field L] [NumberField L] [Algebra F L]

def CyclePoints {k : Type} [Field k] {X : Scheme.{0}} (q : X ⟶ Spec (.of k)) [IsProper q]
    {J : Type} [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra k (E j)]
    [∀ j, Module.Finite k (E j)] (c : ZeroCycle X) : Prop :=
  ∃ x : ∀ j, RationalPoint (structureMap (E j) q),
    ∑ j, ZeroCycle.norm (E j) q (sectionCycle (structureMap (E j) q) (x j).val (x j).property) = c

theorem cyclePoints_of_equiv {k : Type} [Field k] {X : Scheme.{0}} (q : X ⟶ Spec (.of k)) [IsProper q]
    {J : Type} [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra k (E j)]
    [∀ j, Module.Finite k (E j)] {c : ZeroCycle X} (hc : c ∈ effective _)
    (f : residueProduct q c ≃ₐ[k] (∀ j, E j)) : CyclePoints q E c := by
  obtain ⟨_,_,x,_,_,hx⟩ := recover_local_cycle q E hc f
  exact ⟨x,hx⟩

theorem recover_factor_cycle (v : Place F) {c : ZeroCycle (localScheme p v)}
    (hc : c ∈ effective _)
    (h : Nonempty (v.FieldAt ⊗[F] L ≃ₐ[v.FieldAt] residueProduct (Adelic.over p v) c)) :
    CyclePoints (Adelic.over p v) (FactorField F v.FieldAt L) c :=
  cyclePoints_of_equiv _ _ hc (h.some.symm.trans (tensorEquiv F v.FieldAt L))

end
end ConjectureE.Transfer
