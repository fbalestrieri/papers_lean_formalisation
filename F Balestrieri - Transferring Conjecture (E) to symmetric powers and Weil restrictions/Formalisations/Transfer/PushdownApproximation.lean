import Transfer.PushdownCriterion
import Transfer.PushdownRealisation
import Transfer.Pushdown

/-! # Proposition 4.3

The field and points come from Proposition 3.2. Approximation on that
field, proper pushforward and the degree correction give the desired
class over the base field. This calculation uses ordinary Chow groups
at every place, including the archimedean places.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ZeroCycles.Localization
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels
open CompletionFactors Pushdown
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000

attribute [local instance] Weil.rightFactor Pushdown.rightScalars

variable {F : Type} [Field F] [NumberField F] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of F)) [IsProper p]

section Field

variable (L : Type) [Field L] [NumberField L] [Algebra F L]

/-- Testing sets of places lying over a finite set downstairs, as in
the statement of Proposition 4.3, suffices for arbitrary finite sets. -/
theorem pointApproximationAt_iff_preimage (n : ℕ+) (P : Finset ℕ) :
    PointApproximationAt (structureMap L p) n P ↔
      ∀ S : Set (Place F), S.Finite → ∀ t : Points (structureMap L p),
        PrimaryOrthogonal (structureMap L p) P t →
          ∃ a : CH0 (structureMap L p), CH0.degree _ a = 1 ∧ ∀ w : Place L, below F w ∈ S →
            ModN.mkQ n.val (CH0.scalarExtension w.FieldAt _ a) =
              ModN.mkQ n.val (RationalPoint.cls (Adelic.over (structureMap L p) w) (t w)) := by
  constructor
  · exact fun h S hS => h _ (finite_preimage L S hS)
  intro h S hS t ht
  obtain ⟨a,ha,hm⟩ := h _ (hS.image (below F)) t ht
  exact ⟨a,ha,fun w hw => hm w ⟨w,hw,rfl⟩⟩

/-- At one place the congruence of the transferred global class is the
sum of the congruences at all places above it. -/
theorem transfer_local_congr (v : Place F) (a : CH0 (structureMap L p))
    (x : FactorPoints p L v) (t : Points (structureMap L p))
    (ht : ∀ j, t (places F L ⟨v,j⟩) = along (structureMap L p) (fieldEquiv L v j)
        (untranspose p L v.FieldAt (FactorField F v.FieldAt L j) (x j)))
    {n N : ℕ} (hn : n ∣ N) {z : ZeroCycle (localScheme p v)}
    (hz : ∃ w, factorCycle p L v x - z = N • w)
    (hm : ∀ w : Place L, below F w = v →
      ModN.mkQ n (CH0.scalarExtension w.FieldAt _ a) =
        ModN.mkQ n (RationalPoint.cls (Adelic.over (structureMap L p) w) (t w))) :
    ModN.mkQ n (CH0.scalarExtension v.FieldAt p (CH0.transfer p L (CH0.normDescends p L) a)) =
      ModN.mkQ n (CH0.mk (Adelic.over p v) z) := by
  rw [scalarExtension_transfer]
  refine sum_transfer_congr (Adelic.over p v) (FactorField F v.FieldAt L)
    (fun j => transposeChow p L v.FieldAt (FactorField F v.FieldAt L j)
      (CH0.scalarExtension _ (structureMap L p) a)) x rfl hn hz ?_
  intro j
  apply transpose_congr
  apply scalarExtension_congr_equiv _ (fieldEquiv L v j)
  rw [← ht]
  exact hm _ (places_below L v j)

end Field

/-- Proposition 4.3 from the surjectivity direction of Lemma 2.4. -/
theorem proposition_4_3_of_surjectivity (hp : Variety p) [Finite (ModuloConstants p)]
    (surj : ∀ P : Finset ℕ, (∀ l ∈ P, Nat.Prime l) → DisjointPrimary p P)
    (app : PrimaryPointApproximation p) : OrdinaryCycleApproximation p := by
  intro d n hn S hS z hz
  haveI := hp.nonempty p
  obtain ⟨y⟩ := closed_exists p
  obtain ⟨P,hP,_,happ⟩ := app ⟨n,hn⟩
  obtain ⟨A,hA,_,cover⟩ := primary_representatives p P
  obtain ⟨N,hnN,kill⟩ := common_modulus A hA ⟨n,hn⟩
  obtain ⟨T,q,L,hL,hNF,hAL,x,t,hsub,hq,hr,hc,ht,horth⟩ :=
    proposition_3_2_of_surjectivity p hp P (surj P hP) S hS hz y A hA cover N kill
  obtain ⟨a,ha,hm⟩ := (pointApproximationAt_iff_preimage p L _ P).mp (happ L) S hS t horth
  have hd : n ∣ N.val := PNat.dvd_iff.mp hnN
  apply pushdown_adjust p L y hd hq hr a ha S z
  intro v hv
  refine transfer_local_congr p L v a (x v) t (ht v) hd (hc v (hsub hv)).2.2 ?_
  exact fun w hw => hm w (hw.symm ▸ hv)

end
end ConjectureE.Transfer
