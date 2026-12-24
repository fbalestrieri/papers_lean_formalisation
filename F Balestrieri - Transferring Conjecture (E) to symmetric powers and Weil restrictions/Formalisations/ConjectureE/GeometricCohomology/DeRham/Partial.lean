import ConjectureE.GeometricCohomology.DeRham.Local

/-! # Partial graphs and local linear extension -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
namespace Local

variable {X Y Z : TopCat.{0}} {x y : X}

variable {A C : Term X} {B D : Term Y} {f : Y ⟶ X}

/-- A map of sections over a continuous map, with equality of germs
at the image point implying equality of germs at the source. -/
def Over (f : Y ⟶ X) (L : A →ₗ[ℝ] B) :=
  ∀ y : Y, ∀ u ∈ A.van (f y), L u ∈ B.van y

def Interpolates (B : Term Y) :=
  ∀ M : Y → Set B,
    (∀ y b, b ∈ M y → ∀ᶠ z in 𝓝 y, b ∈ M z) →
    (∀ y b c, b ∈ M y → c ∈ M y → At y b c) →
    ∃ b, ∀ y c, c ∈ M y → At y b c

def Valid (f : Y ⟶ X) (K : Submodule ℝ (A × B)) :=
  ∀ y : Y, ∀ p ∈ K, p.1 ∈ A.van (f y) → p.2 ∈ B.van y

namespace Valid

variable {K : Submodule ℝ (A × B)}

theorem unique (h : Valid f K) {p q : A × B} (hp : p ∈ K) (hq : q ∈ K)
    {y : Y} (he : At (f y) p.1 q.1) : At y p.2 q.2 :=
  h y (p-q) (K.sub_mem hp hq) he

theorem maximal (h : Valid f K) :
    ∃ L, K ≤ L ∧ Maximal (Valid f) L := by
  apply zorn_le_nonempty₀ {J : Submodule ℝ (A × B) | Valid f J} _ K h
  intro c hc chain d hd
  letI : Nonempty c := ⟨⟨d,hd⟩⟩
  let L : Submodule ℝ (A × B) := ⨆ J : c, J.val
  refine ⟨L,?_,fun J hJ => le_iSup (fun I : c => I.val) ⟨J,hJ⟩⟩
  intro y p hp hp'
  obtain ⟨J,hJ⟩ := (Submodule.mem_iSup_of_directed
    (fun I : c => I.val) (fun I J => by
      obtain ⟨L,hL,hI,hJ⟩ := chain.directedOn I.val I.property J.val J.property
      exact ⟨⟨L,hL⟩,hI,hJ⟩)).mp hp
  exact (show Valid f J.val from hc J.property) y p hJ hp'

theorem interpolate (h : Valid f K) (hi : Interpolates B) (a : A) :
    ∃ b : B, ∀ y : Y, ∀ p ∈ K, At (f y) p.1 a → At y b p.2 := by
  let M := fun y => {b : B | ∃ u : A, (u,b) ∈ K ∧ At (f y) u a}
  have hm (y : Y) (b : B) (hb : b ∈ M y) : ∀ᶠ z in 𝓝 y, b ∈ M z := by
    obtain ⟨u,hu,he⟩ := hb
    exact ((f.hom.continuous.continuousAt.tendsto).eventually he.near).mono
      fun _ h' => ⟨u,hu,h'⟩
  have he (y : Y) (b c : B) (hb : b ∈ M y) (hc : c ∈ M y) : At y b c := by
    obtain ⟨u,hu,eu⟩ := hb
    obtain ⟨v,hv,ev⟩ := hc
    exact h.unique hu hv (eu.trans ev.symm)
  obtain ⟨b,hb⟩ := hi M hm he
  exact ⟨b,fun y p hp hy => hb y p.2 ⟨p.1,hp,hy⟩⟩

end Valid
end Local
end DeRham

end
end ConjectureE.GeometricCohomology
