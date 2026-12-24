import ConjectureE.ComparisonTheory.ComparisonQuotient

/-! # Global sections and the boundary of the analytic complex -/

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

def transportRaw {u : X ⟶ Spec CField} (e : u = p) (K : Type) [AddCommGroup K] (k : ℕ) :
    (layer u K k).Raw ≃+ (layer p K k).Raw := by subst u; exact AddEquiv.refl _

def transportReg {u : X ⟶ Spec CField} (e : u = p) (K : Type) [AddCommGroup K] (k : ℕ) :
    (layer u K k).sections ≃+ (layer p K k).sections := by subst u; exact AddEquiv.refl _

theorem transport_border {u : X ⟶ Spec CField} (e : u = p) (k : ℕ)
    (s : (layer u K k).Raw) :
    transportReg p e K (k+1) ((layer u K k).border s) =
      (layer p K k).border (transportRaw p e K k s) := by subst u; rfl

theorem transport_map {u : X ⟶ Spec CField} {v : Y ⟶ Spec CField}
    (e : u = p) (d : v = q) (i : Y ⟶ X) (hi : i ≫ p = q) (hi' : i ≫ u = v)
    (a : K →+ L) (k : ℕ) (s : (layer u K k).sections) :
    transportReg q d L k ((stageAlong i hi' a k).global s) =
      (stageAlong i hi a k).global (transportReg p e K k s) := by subst u; subst v; rfl

variable [Smooth p] (K : Type) [AddCommGroup K] (k : ℕ)

def raw : (integers X ⟶ stage p K k) ≃+ (layer p K k).Raw :=
  (sections _).trans (transportRaw p (Category.id_comp p) K k)

def regular : (integers X ⟶ cycles p K k) ≃+ (layer p K k).sections :=
  ((sections _).trans (identify p K k (Brauer.topTest X))).trans
    (transportReg p (Category.id_comp p) K k)

theorem regular_spill (t : integers X ⟶ stage p K k) :
    regular p K (k+1) (t ≫ spill p K k) = (layer p K k).border (raw p K k t) := by
  change transportReg p (Category.id_comp p) K (k+1) (identify p K (k+1) (Brauer.topTest X)
    (atTest (spill p K k) _ (sections _ t))) = _
  rw [identify_spill]
  exact transport_border p (Category.id_comp p) k _

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
