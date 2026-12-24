import Transfer.ReconstructionFactors
import Transfer.ReconstructionUniform
import Transfer.SymmetricRealisation

/-! # Reconstructing the degree-one class from the auxiliary field -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.AuxiliaryProduct
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.WeilEvaluation
open ConjectureEGeometry.ZeroCycles.Localization (Factor FactorField)
namespace ConjectureE.Transfer.Reconstruction
open ZeroCycle Adelic GeometricModels SheafLift Symmetric Pushdown CompletionFactors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 420000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra Weil.rightFactor Pushdown.rightScalars
  Weil.factorCharZero ZeroCycle.finite_over_base

variable {k L K : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    [Field K] [NumberField K] [Algebra L K] {X : Scheme.{0}} {p : X ⟶ space k} [IsProper p]
    {σ τ : Type} {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)}
    [IsClosedImmersion i] {m : ℕ} {l : Fin m} {M : MarkedResolution p i l}

local notation "p₁" => structureMap L p
local notation "p₂" => structureMap K (p₁)
local notation "s₁" => structureMap L M.s
local notation "b" => Module.finBasis L K

variable [∀ v : Place L, Algebra k v.FieldAt]
    [∀ v : Place L, IsScalarTower k L v.FieldAt]

/-- Proposition 4.2 after obtaining the compatible tuples. -/
theorem reconstruct (hp : Variety p) (hm : Module.finrank L K = m)
    (n : ℕ+) (S : Set (Place L)) (hne : S.Nonempty) (t : Points (s₁))
    (x : ∀ v, FactorPoints (p₁) K v)
    (hx : ∀ v ∈ S, ∃ C : LocalData M v (t v) n, Compatible C K (x v))
    (z : CH0 (p₂)) (hz : CH0.degree _ z = 1)
    (u : Points (p₂))
    (he : ∀ v r, u (places L K ⟨v,r⟩) = along (p₂) (fieldEquiv K v r)
      (untranspose (p₁) K v.FieldAt (FactorField L v.FieldAt K r) (x v r)))
    (hc : ∀ w, ModN.mkQ n.val (CH0.scalarExtension w.FieldAt (p₂) z) =
       ModN.mkQ n.val (RationalPoint.cls _ (u w))) :
    ∃ a : CH0 (s₁), CH0.degree _ a = 1 ∧ ∀ v ∈ S,
      ModN.mkQ n.val (CH0.scalarExtension v.FieldAt _ a) =
        ModN.mkQ n.val (RationalPoint.cls _ (t v)) := by
  haveI : Nonempty (Fin m) := ⟨l⟩
  have hL : Variety (p₁) := ProjectiveSpace.variety_extension p hp (toBase k L)
  have hK : Variety (p₂) := ProjectiveSpace.variety_extension (p₁) hL (toBase L K)
  obtain ⟨d,j,hj,-⟩ := hK.projective
  let W := ProjectiveWeil.structureMap b (p₂) (i := j)
  have hW : Variety W := weil_variety (k := L) _ hK j
  haveI := hW.proper W
  let T (v : Place L) := Weil.localPoint (L := v.FieldAt) b (p₂) j (tuple (v := v) (x v))
  obtain ⟨v₀,hv₀⟩ := hne
  obtain ⟨C₀,hC₀⟩ := hx v₀ hv₀
  obtain ⟨Φ,hΦ,hΦ'⟩ := (diagram j).graph hW hm M (T v₀) C₀.u (displays j C₀ (x v₀) hC₀)
  refine ⟨Φ (Weil.norm b (p₂) j z),?_,?_⟩
  · rw [hΦ,Weil.lemma_4_1_ii,hz,one_pow]
  intro v hv
  obtain ⟨C,hC⟩ := hx v hv
  refine (hΦ' (T v) C.y C.u (displays j C (x v) hC) C.comm _
    (Weil.norm_localPoint (L := v.FieldAt) b (p₂) j hK.projective z
      (tuple (v := v) (x v)) n.val ?_)).trans C.congr
  intro r
  apply scalarExtension_congr_equiv _ (fieldEquiv K v r)
  have h := hc (places L K ⟨v,r⟩)
  rw [he] at h
  exact h

/-- Apply the uniform approximation theorem over the chosen auxiliary
number field, then transfer its global class back to the marked model. -/
theorem of_realised (hp : Variety p) (hE : ExactAfter p) (fin : FiniteOverExtensions p)
    (x₀ : ClosedPoint X) (n : ℕ+) (P : Finset ℕ)
    (hP : ∀ l : ℕ, Nat.Prime l → l ∣ n.val * (degree p (point x₀)).toNat → l ∈ P)
    (S : Set (Place L)) (hne : S.Nonempty) (t : Points (s₁)) (H : Realised M P n S t) :
    ∃ a : CH0 (s₁), CH0.degree _ a = 1 ∧ ∀ v ∈ S,
      ModN.mkQ n.val (CH0.scalarExtension v.FieldAt _ a) =
        ModN.mkQ n.val (RationalPoint.cls _ (t v)) := by
  obtain ⟨E,_,_,_,x,u,hm,hu,he,hx⟩ := H
  obtain ⟨z,hz,hz'⟩ := uniform_after_extension hp hE fin x₀ n P hP u hu
  exact reconstruct hp hm n S hne t x hx z hz u he hz'

end
end ConjectureE.Transfer.Reconstruction
