import ConjectureE.ComparisonTheory.CurveEnumerate

/-! # Trivializing a complement of finitely many moving points -/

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

theorem straighten (f : X ⟶ B) (j : X → B × ℂ) (hj : IsEmbedding j)
    (hf : ∀ x, (j x).1 = f x)
    (V : Set B) (S : Set ℂ) (e : V × ℂ ≃ₜ V × ℂ) (h₁ : ∀ t, (e t).1 = t.1)
    (h₂ : ∀ t : V × ℂ, (t.1.val,t.2) ∈ Set.range j ↔ (e.symm t).2 ∈ S) :
    ∃ b : over f V ≃ₜ V × S, ∀ z, (b z).1.val = f z.val := by
  let i (z : over f V) : V × ℂ := (⟨f z.val,z.property⟩,(j z.val).2)
  have he (z : over f V) : ((i z).1.val,(i z).2) = j z.val :=
    Prod.ext (hf _).symm rfl
  have hi : IsEmbedding i := by
    refine IsEmbedding.of_comp
      (((f.hom.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
        (hj.continuous.comp continuous_subtype_val).snd)
      (g := fun z : V × ℂ => (z.1.val,z.2)) (continuous_fst.subtype_val.prodMk continuous_snd) ?_
    rw [show (fun z : V × ℂ => (z.1.val,z.2)) ∘ i = j ∘ Subtype.val from funext he]
    exact hj.comp IsEmbedding.subtypeVal
  let k (z : over f V) : V × S :=
    ((e.symm (i z)).1,⟨(e.symm (i z)).2,(h₂ _).mp ⟨z.val,(he z).symm⟩⟩)
  have hk : IsEmbedding k := by
    have H := e.symm.isEmbedding.comp hi
    exact IsEmbedding.of_comp
      (H.continuous.fst.prodMk (H.continuous.snd.subtype_mk _))
      (g := fun z : V × S => (z.1,z.2.val)) (continuous_fst.prodMk continuous_snd.subtype_val) H
  have hsurj : Function.Surjective k := by
    rintro ⟨u,v⟩
    let t := e (u,v.val)
    have ht : e.symm t = (u,v.val) := e.symm_apply_apply _
    obtain ⟨z,hz⟩ := (h₂ t).mpr (by rw [ht]; exact v.property)
    have he : f z = t.1.val := (hf z).symm.trans (congrArg Prod.fst hz)
    let w : over f V := ⟨z,Eq.mpr (congrArg (· ∈ V) he) t.1.property⟩
    have hw : i w = t := Prod.ext (Subtype.ext he) (congrArg (@Prod.snd B ℂ) hz)
    refine ⟨w,Prod.ext ?_ (Subtype.ext ?_)⟩
    · exact congrArg (@Prod.fst V ℂ) ((congrArg e.symm hw).trans ht)
    · exact congrArg Prod.snd ((congrArg e.symm hw).trans ht)
  refine ⟨hk.toHomeomorphOfSurjective hsurj,fun z => ?_⟩
  have h := h₁ (e.symm (i z))
  rw [e.apply_symm_apply] at h
  exact congrArg Subtype.val h.symm

end Punctures
end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
