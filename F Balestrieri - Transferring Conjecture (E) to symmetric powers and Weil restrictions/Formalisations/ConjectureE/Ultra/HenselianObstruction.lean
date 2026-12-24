import ConjectureE.Ultra.ObstructionPair
import ConjectureE.Ultra.PseudoFinite

/-! # The degree comparison via one Henselian local ring -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} [IsProper p] {l : ℕ}

theorem prolong_unlinked {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (b : k →+* R)
    {x y : space K ⟶ X} (hx : x ≫ p = spec ((algebraMap R K).comp b))
    (h : x ≫ p = y ≫ p) (hu : ¬Linked p l x y) :
    ∃ a c : space R ⟶ X, a ≫ p = c ≫ p ∧ ¬Linked p l a c := by
  let z := pullback.lift x y h
  obtain ⟨w,hw⟩ := Hensel.prolong (pullback.fst p p ≫ p) z b
    (by rw [← Category.assoc,show z ≫ _ = x from pullback.lift_fst ..,hx])
  refine ⟨w ≫ pullback.fst p p,w ≫ pullback.snd p p,
    by simp only [Category.assoc,pullback.condition],fun ha => hu ?_⟩
  have he := ha.pull (spec (algebraMap R K))
  rw [← Category.assoc,← Category.assoc,hw] at he
  simpa only [z,pullback.lift_fst,pullback.lift_snd] using he

theorem henselian_of_sequence [NumberField k] (hl : Nat.Prime l)
    (B : ℕ → Obstruction p l)
    (hB : ∀ c : k, ∀ᶠ i in atTop, (B i).data.Contains (algebraMap k (B i).L c)) :
    ∃ (R F : Type) (_ : CommRing R) (_ : HenselianLocalRing R) (_ : Field F)
      (_ : CharZero F) (_ : PseudoFinite F) (π : R →+* F), Function.Surjective π ∧
        ∃ x y : space R ⟶ X, x ≫ p = y ≫ p ∧ ¬Linked p l x y := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨B,hB,x,y,hx,e,hu⟩ := pair_of_sequence hl B hB U hU
  let A := fun i => (B i).data.A
  let K := fun i => (B i).L
  let G := fun i => IsLocalRing.ResidueField (A i)
  let R := Product U A
  let F := Product U G
  letI : Algebra R (Product U K) := (map U (fun i => algebraMap (A i) (K i))).toAlgebra
  haveI : IsFractionRing R (Product U K) := fraction U A K rfl
  obtain ⟨b,hb⟩ := integral_base U A K (fun i => algebraMap k (K i)) hB
  let π := map U (fun i => IsLocalRing.residue (A i))
  letI : Algebra k F := (π.comp b).toAlgebra
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨P⟩ := pseudo_finite hU G
  refine ⟨R,F,inferInstance,inferInstance,inferInstance,inferInstance,P,π,
    map_onto U _ (fun i => IsLocalRing.residue_surjective),?_⟩
  exact prolong_unlinked b (hx.trans (congrArg spec hb.symm)) e hu

end
end ConjectureE.Ultra
