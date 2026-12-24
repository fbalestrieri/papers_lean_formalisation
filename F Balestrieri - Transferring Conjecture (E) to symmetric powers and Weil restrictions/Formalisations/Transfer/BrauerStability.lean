import Transfer.BrauerDescent
import Transfer.BrauerTorsion
import Transfer.PicardFiniteness

/-! # Surjectivity in Lemma 2.4 over the original number field

Use a single finite geometric Kummer group. This avoids requiring a single
field to split an unbounded collection of primary torsion groups. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer
open SheafLift Brauer
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {k L : Type} [Field k] [Field L] [Algebra k L] {X : Scheme.{0}} (p : X ⟶ space k) {n : ℕ}

variable [NumberField k]

/-- Surjectivity in Lemma 2.4. The extension is chosen before L and before any local points.
The tensor field condition is linear disjointness. -/
theorem lemma_2_4_surjective_of_finite [Finite (ModuloConstants p)] (hp : Variety p)
    (P : Finset ℕ) (hP : ∀ ℓ ∈ P, Nat.Prime ℓ) :
    ∃ M : Level k, ∀ (L : Type) [Field L] [Algebra k L] [Module.Finite k L],
      IsField (M ⊗[k] L) → ∀ c : ModuloConstants (extensionStructure L p),
        Primary P c → ∃ a : ModuloConstants p, Primary P a ∧ restrictModulo p L a = c := by
  let n := Nat.card (ModuloConstants p) * P.prod id
  have hn : 0 < n := Nat.mul_pos Nat.card_pos (Finset.prod_pos fun ℓ h => (hP ℓ h).pos)
  have hn' := Nat.mul_pos (by decide : 0 < 2) hn
  obtain ⟨M,hs⟩ := kummer_splitting p hp hn'
  refine ⟨M,?_⟩
  intro L _ _ _ hd c hc
  apply primary_preimage_of_range (restrictModulo p L) P c hc
  refine range_primary_of_level (restrictModulo p L) P ?_ c hc
  intro u hu
  haveI := hp.proper p
  haveI : IsProper (extensionStructure L p) :=
    inferInstanceAs (IsProper (pullback.snd p (fieldExtensionMap L)))
  haveI : NumberField L := NumberField.of_module_finite k L
  obtain ⟨b,hb,hc'⟩ := torsion_representative_twice (extensionStructure L p) hn u hu
  obtain ⟨v,hv⟩ := kummer_lift_of_charZero _ _ (extensionStructure L p) hn' b hb
  have he : kummerBrauer _ _ hn' v = b := Subtype.ext hv
  rw [← hc',← he]
  exact descend_kummer_modulo_of_first p hp (first_of_picard hp (picard_of_finite hp)) hn' hs hd v

end
end ConjectureE.Transfer
