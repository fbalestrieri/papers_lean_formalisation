import Transfer.BirationalTransfer

/-! # Uniform approximation after successive extensions of number fields -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.WeilEvaluation
namespace ConjectureE.Transfer.Reconstruction
open ZeroCycle Adelic GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

variable {k L K : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    [Field K] [NumberField K] [Algebra L K] {X : Scheme.{0}} {p : X ⟶ space k} [IsProper p]

local notation "p₁" => structureMap L p
local notation "p₂" => structureMap K (p₁)

/-- The same finite set of primes from X works for repeated scalar
extensions. We use the canonical isomorphism identifying a two-step
base change with the direct extension from k to K. -/
theorem uniform_after_extension (hp : Variety p) (hE : ExactAfter p) (fin : FiniteOverExtensions p)
    (x₀ : ClosedPoint X) (n : ℕ+) (P : Finset ℕ)
    (hP : ∀ l : ℕ, Nat.Prime l → l ∣ n.val * (degree p (point x₀)).toNat → l ∈ P)
    (u : Points (p₂)) (hu : PrimaryOrthogonal (p₂) P u) :
    ∃ z : CH0 (p₂), CH0.degree _ z = 1 ∧ ∀ v,
      ModN.mkQ n.val (CH0.scalarExtension v.FieldAt _ z) =
        ModN.mkQ n.val (RationalPoint.cls _ (u v)) := by
  letI : Algebra k K := ((algebraMap L K).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L K := IsScalarTower.of_algebraMap_eq' rfl
  have hK : Variety (structureMap K p) := ProjectiveSpace.variety_extension p hp (toBase k K)
  have hL : Variety (p₁) := ProjectiveSpace.variety_extension p hp (toBase k L)
  have hLK : Variety (p₂) := ProjectiveSpace.variety_extension (p₁) hL (toBase L K)
  have fin' : FiniteOverExtensions (p₂) :=
    Cyclic.finite_after (p₁) (Cyclic.finite_after p fin L) K
  let j := (iteratedExtensionIso L K p).hom
  let i := 𝟙 (extended K (p₁))
  haveI := hLK.nonempty
  haveI : Nonempty ↥(ZeroCycles.scalarExtension K (ZeroCycles.extensionStructure L p)) := hLK.nonempty
  have he : j ≫ structureMap K p = i ≫ (p₂) :=
    (iteratedExtensionIso_structure L K p).trans (Category.id_comp _).symm
  let r (v : Place K) := (u v).val ≫ ZeroCycle.projection v.FieldAt (p₂)
  have hr (v : Place K) : r v = r v ≫ i := (Category.comp_id _).symm
  obtain ⟨t,ht,ht'⟩ := Birational.push_primary hLK fin' i j he u hu r hr
  obtain ⟨z,hz,hz'⟩ := uniform_primary hp hE fin x₀ n P hP K t ht
  obtain ⟨G,hG⟩ := Birational.graph hK hLK.projective j i he.symm
  exact ⟨G.action z,(G.degree z).trans hz,
    fun v => Birational.Graph.congr hG (t v) (u v) (r v) (ht' v) (hr v) z (hz' v)⟩

end
end ConjectureE.Transfer.Reconstruction
