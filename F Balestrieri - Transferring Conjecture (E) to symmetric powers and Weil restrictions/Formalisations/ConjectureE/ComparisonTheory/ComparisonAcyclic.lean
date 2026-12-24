import ConjectureE.ComparisonTheory.ComparisonDiscontinuous
import ConjectureE.ComparisonTheory.ComparisonExact
import Mathlib.Algebra.Category.Grp.EnoughInjectives

/-! # Vanishing of the higher étale cohomology of discontinuous sections -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace Comparison

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

variable {ι : Type} (π : ι → (pt ⟶ X)) {A B C : ι → AddCommGrpCat.{0}}

abbrev familyMid (A : ι → AddCommGrpCat.{0}) := fun i => mid (A i)
abbrev familyNext (A : ι → AddCommGrpCat.{0}) := fun i => nextObj (A i)

abbrev enter (A : ι → AddCommGrpCat.{0}) : all π A ⟶ all π (familyMid A) :=
  allMap π (fun i => Injective.ι (A i))

abbrev leave (A : ι → AddCommGrpCat.{0}) : all π (familyMid A) ⟶ all π (familyNext A) :=
  allMap π (fun i => SheafLift.proj (A i))

def allSequence (A : ι → AddCommGrpCat.{0}) : ShortComplex (Ab X) :=
  ShortComplex.mk (enter π A) (leave π A)
    (all_zero π fun i => cokernel.condition (Injective.ι (A i)))

theorem leave_surj (U : X.Etale) : Function.Surjective (atTest (leave π A) U) :=
  all_surj π (fun i => (AddCommGrpCat.epi_iff_surjective (SheafLift.proj (A i))).mp inferInstance) U

theorem all_short (A : ι → AddCommGrpCat.{0}) : (allSequence π A).ShortExact := by
  apply sec_short_exact
  · exact all_inj π (a := fun i => Injective.ι (A i))
      (fun i => (AddCommGrpCat.mono_iff_injective _).mp inferInstance)
  · exact all_exact π (a := fun i => Injective.ι (A i)) (b := fun i => SheafLift.proj (A i))
      fun i => (ShortComplex.ab_exact_iff _).mp (exact_row (A i)).exact
  · exact leave_surj π

theorem global_surj {F G : Ab X} (j : F ⟶ G)
    (hj : Function.Surjective (atTest j (Brauer.topTest X))) (f : integers X ⟶ G) :
    ∃ g, g ≫ j = f := by
  obtain ⟨s,hs⟩ := hj (sections G f)
  obtain ⟨g,rfl⟩ := (sections F).surjective s
  exact ⟨g,(sections G).injective hs⟩

theorem exact_degree_zero {S : ShortComplex (Ab X)} (h : S.ShortExact)
    (hs : Function.Surjective (atTest S.g (Brauer.topTest X)))
    (y : Sheaf.H.{0} S.X₃ 0) : y.comp h.extClass rfl = 0 := by
  obtain ⟨f,rfl⟩ := Ext.addEquiv₀.symm.surjective y
  obtain ⟨g,rfl⟩ := global_surj S.g hs f
  change (Ext.mk₀.{0} (g ≫ S.g)).comp h.extClass rfl = 0
  rw [← Ext.mk₀_comp_mk₀,Ext.comp_assoc_of_second_deg_zero,h.comp_extClass,Ext.comp_zero]

/-- Every stalk group embeds in an injective group. The resulting sheaf is
injective, and the quotient map remains onto on all discontinuous sections. -/
theorem acyclic (A : ι → AddCommGrpCat.{0}) (k : ℕ) (u : Sheaf.H.{0} (all π A) (k+1)) :
    u = 0 := by
  induction k generalizing A with
  | zero =>
    haveI : Injective (allSequence π A).X₂ :=
      all_injective π (A := familyMid A) fun i => inferInstanceAs (Injective (mid (A i)))
    obtain ⟨v,rfl⟩ := Ext.covariant_sequence_exact₁ (integers X) (all_short π A) u
      (Ext.eq_zero_of_injective _) (show 0 + 1 = 1 from rfl)
    exact exact_degree_zero (all_short π A) (leave_surj π _) v
  | succ k ih =>
    haveI : Injective (allSequence π A).X₂ :=
      all_injective π (A := familyMid A) fun i => inferInstanceAs (Injective (mid (A i)))
    obtain ⟨v,rfl⟩ := Ext.covariant_sequence_exact₁ (integers X) (all_short π A) u
      (Ext.eq_zero_of_injective _) (show (k+1) + 1 = k+1+1 from rfl)
    have hv : v = 0 := ih (familyNext A) v
    rw [hv,Ext.zero_comp]

end Comparison

end Jet.Analytification

end
end ConjectureE.GeometricCohomology
