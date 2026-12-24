import ConjectureE.ComparisonTheory.CurveStraighten
import ConjectureE.ComparisonTheory.CurveMove

/-! # Bundles of punctured affine lines -/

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

/-- The complement of a finite covering embedded over the base
in a trivial complex line is a locally trivial fibre bundle. -/
theorem complement (f : X ⟶ B) (j : X → B × ℂ) (hj : IsEmbedding j)
    (hf : ∀ x, (j x).1 = f x)
    (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (hw : Continuous w)
    (hi : ∀ a b, p a = p b → w a = w b → a = b)
    (h : ∀ b t, (b,t) ∈ Set.range j ↔ ¬ ∃ a : Z, p a = b ∧ w a = t) :
    LocalProduct f := by
  intro x
  haveI : Fintype (fibre p x) := (hfin x).fintype
  obtain ⟨U,hu,hx,t,ht,h₁,h₂⟩ := enumerate hp hw hi x
  obtain ⟨V,hv,hv',hx',e,he,he'⟩ := move_points hu hx t ht h₁
  let S := (Set.range (fun i => t i x))ᶜ
  have H (z : V × ℂ) : (z.1.val,z.2) ∈ Set.range j ↔ (e.symm z).2 ∈ S := by
    obtain ⟨⟨b,y⟩,rfl⟩ := e.surjective z
    rw [h,e.symm_apply_apply,he,← h₂ _ (hv b.property)]
    apply not_congr
    constructor
    · rintro ⟨i,hi⟩
      have hh : e (b,t i x) = e (b,y) := (he' b i).trans (Prod.ext (he (b,y)).symm hi)
      exact ⟨i,congrArg Prod.snd (e.injective hh)⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,(congrArg Prod.snd (he' b i).symm).trans
        (congrArg (fun z => (e (b,z)).2) hi)⟩
  obtain ⟨b,hb⟩ := straighten f j hj hf V S e he H
  exact ⟨V,hv',hx',TopCat.of S,b,hb⟩

end Punctures
end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
