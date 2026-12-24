import ConjectureE.ComparisonTheory.ComparisonSections

/-! # Dimension shift along the discontinuous stage -/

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

open Godement

variable {K L M : Type} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]

variable (p : X ⟶ Spec CField)

variable [Smooth p] (K : Type) [AddCommGroup K] (k : ℕ)

def delta (r : ℕ) :
    Sheaf.H.{0} (quotient p K k) r →+ Sheaf.H.{0} (cycles p K k) (r+1) :=
  (row_exact p K k).extClass.postcomp (integers X) rfl

theorem delta_surj (r : ℕ) : Function.Surjective (delta p K k r) := by
  intro t
  exact Ext.covariant_sequence_exact₁ (integers X) (row_exact p K k) t
    (stage_acyclic p K k r _) rfl

theorem delta_kernel (r : ℕ) (s : Sheaf.H.{0} (quotient p K k) r) :
    delta p K k r s = 0 ↔
      ∃ t : Sheaf.H.{0} (stage p K k) r, extPost t (descend p K k) = s := by
  constructor
  · exact Ext.covariant_sequence_exact₃ (integers X) (row_exact p K k) s rfl
  · rintro ⟨t,rfl⟩
    change (t.comp (Ext.mk₀ (quotientRow p K k).g) (add_zero r)).comp
      (row_exact p K k).extClass rfl = 0
    rw [Ext.comp_assoc_of_second_deg_zero,(row_exact p K k).comp_extClass,Ext.comp_zero]

def deltaEquiv (r : ℕ) :
    Sheaf.H.{0} (quotient p K k) (r+1) ≃+ Sheaf.H.{0} (cycles p K k) (r+1+1) :=
  AddEquiv.ofBijective (delta p K k (r+1)) (by
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_,delta_surj p K k _⟩
    intro s hs
    obtain ⟨t,rfl⟩ := (delta_kernel p K k _ s).mp hs
    rw [stage_acyclic p K k r t,extPost,Ext.zero_comp])

def step (r : ℕ) :
    Sheaf.H.{0} (cycles p K k) (r+1+1) →+ Sheaf.H.{0} (cycles p K (k+1)) (r+1) :=
  ((Ext.mk₀ (includeQ p K k)).postcomp (integers X) (add_zero (r+1))).comp
    (deltaEquiv p K k r).symm.toAddMonoidHom

theorem step_delta (r : ℕ) (s : Sheaf.H.{0} (quotient p K k) (r+1)) :
    step p K k r (delta p K k (r+1) s) = extPost s (includeQ p K k) := by
  change extPost ((deltaEquiv p K k r).symm (deltaEquiv p K k r s)) _ = _
  rw [AddEquiv.symm_apply_apply]

theorem step_bijective [IsIso (includeQ p K k)] (r : ℕ) :
    Function.Bijective (step p K k r) := by
  have H (s : Sheaf.H.{0} (cycles p K (k+1)) (r+1)) :
      step p K k r (delta p K k (r+1) (extPost s (inv (includeQ p K k)))) = s := by
    rw [step_delta,post_post,IsIso.inv_hom_id,extPost,Ext.comp_mk₀_id]
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,fun s => ⟨_,H s⟩⟩
  intro t ht
  obtain ⟨s,rfl⟩ := delta_surj p K k (r+1) t
  rw [step_delta] at ht
  have he := congrArg (fun u => extPost u (inv (includeQ p K k))) ht
  dsimp only at he
  rw [post_post,IsIso.hom_inv_id,extPost,Ext.comp_mk₀_id,extPost,Ext.zero_comp] at he
  rw [he,map_zero]

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
