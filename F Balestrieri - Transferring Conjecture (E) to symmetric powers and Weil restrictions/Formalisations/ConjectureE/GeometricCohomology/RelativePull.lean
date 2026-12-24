import ConjectureE.GeometricCohomology.SimplexSupport

/-! # Functoriality for continuous maps of pairs -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Excision

open CategoryTheory AlgebraicTopology

open scoped Simplicial
open Cohomology Subdivision
variable {K : Type} [CommRing K] {n : ℕ}
    {X Y Z A B C : TopCat.{0}}
    {i : A ⟶ X} {j : B ⟶ Y} {f : Y ⟶ X}

abbrev Rel (i : A ⟶ X) (K : Type) [CommRing K] (n : ℕ) :=
  Relative (push i) K n

abbrev Roc (i : A ⟶ X) (K : Type) [CommRing K] (n : ℕ) :=
  rCycles (push i) K n

/-- A map of pairs (Y,B) → (X,A), with the target written as an embedding. -/
structure Pair (i : A ⟶ X) (j : B ⟶ Y) (f : Y ⟶ X) : Prop where
  emb : Topology.IsEmbedding i
  maps : ∀ b : B, f (j b) ∈ Set.range i

namespace Pair

variable (h : Pair i j f)

include h in
theorem cut_zero {u : SC X K n} (hu : cut i K n u = 0) :
    cut j K n (cut f K n u) = 0 := by
  apply simplex_ext (P := Sing B)
  intro σ
  refine (cut_apply j _ σ).trans ((cut_apply f _ _).trans ?_)
  exact (cut_zero_iff h.emb u).mp hu _ (fun t => h.maps (morph σ (ULift.up t)))

def onCycles (h : Pair i j f) (K : Type) [CommRing K] (n : ℕ) :
    Roc i K n →ₗ[K] Roc j K n :=
  ((cut f K n).domRestrict _).codRestrict _ (fun x =>
    ⟨show deriv (cut f K n x.val) = 0 from by
      rw [← cut_deriv,show deriv x.val = 0 from x.property.1,map_zero],
     h.cut_zero x.property.2⟩)

def onRel (h : Pair i j f) (K : Type) [CommRing K] (n : ℕ) :
    Rel i K n →ₗ[K] Rel j K n :=
  (rBoundaries (push i) K n).mapQ (rBoundaries (push j) K n) (h.onCycles K n) (by
    rintro _ ⟨u,rfl⟩
    exact ⟨⟨cut f K (n-1) u.val,h.cut_zero u.property⟩,
      Subtype.ext (d_map (push f) (RingHom.id K) u.val n)⟩)

theorem forget_naturality (x : Rel i K n) :
    forgetRel (push j) K n (h.onRel K n x) =
      restrict f K n (forgetRel (push i) K n x) := by
  obtain ⟨u,rfl⟩ := (rBoundaries (push i) K n).mkQ_surjective x
  rfl

end Pair

end Node.Excision

end
end ConjectureE.GeometricCohomology
