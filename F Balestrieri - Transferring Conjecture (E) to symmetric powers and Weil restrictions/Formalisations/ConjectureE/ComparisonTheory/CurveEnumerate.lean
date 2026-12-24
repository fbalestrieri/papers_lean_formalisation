import ConjectureE.ComparisonTheory.CurveCovering

/-! # Local enumeration of the punctures -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.BundleLeray

open CategoryTheory TopologicalSpace Topology Filter Direct
open scoped NNReal

namespace Punctures

variable {T ι : Type} [TopologicalSpace T] [Fintype ι]

variable {B X Z : TopCat.{0}} {p : Z ⟶ B} {w : Z → ℂ}

theorem enumerate (hp : IsCoveringMap p) (hw : Continuous w)
    (hi : ∀ a b, p a = p b → w a = w b → a = b) (x : B) :
    ∃ (U : Set B) (_ : IsOpen U) (_ : x ∈ U) (t : fibre p x → B → ℂ),
      (∀ i, ContinuousOn (t i) U) ∧ Function.Injective (fun i => t i x) ∧
        ∀ b ∈ U, ∀ z, z ∈ Set.range (fun i => t i b) ↔ ∃ a : Z, p a = b ∧ w a = z := by
  classical
  obtain ⟨_,U,hx,hu,_,e,he⟩ := hp x
  let c : Box p U (fibre p x) := ⟨e,he⟩
  let t (i : fibre p x) (b : B) := if hb : b ∈ U then w (e.symm (⟨b,hb⟩,i)).val else 0
  have E (i : fibre p x) (b : B) (hb : b ∈ U) :
      t i b = w (e.symm (⟨b,hb⟩,i)).val := dif_pos hb
  refine ⟨U,hu,hx,t,fun i => ?_,?_,?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    exact (hw.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const)).subtype_val).congr
      (fun z => (E i z.val z.property).symm)
  · intro i j h
    have H := hi _ _ ((c.inv ⟨x,hx⟩ i).trans (c.inv ⟨x,hx⟩ j).symm)
      ((E i x hx).symm.trans (h.trans (E j x hx)))
    exact congrArg Prod.snd (e.symm.injective (Subtype.ext H))
  · intro b hb z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,c.inv ⟨b,hb⟩ i,(E i b hb).symm⟩
    · rintro ⟨a,rfl,rfl⟩
      let z : over p U := ⟨a,hb⟩
      have hh : (⟨p a,hb⟩ : U) = (e z).1 := Subtype.ext (he z).symm
      refine ⟨(e z).2,?_⟩
      change t (e z).2 (p a) = _
      rw [E _ _ hb,hh,Prod.mk.eta,e.symm_apply_apply]

end Punctures
end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
