import ConjectureE.BrauerGeometry.TraceGeneration

/-! # Units and first Kummer classes on large opens -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]
open RootTrace Purity TopologicalSpace Divisor
variable [CharZero k] {l n : ℕ}

variable [AlgebraicGeometry.IsIntegral X] (p : X ⟶ space k) [Smooth p]
    (j : Y ⟶ X) [IsOpenImmersion j] [Nonempty Y]
include p

theorem units_surjective (h : ∀ t : X, CodimOne t → t ∈ Set.range j) :
    Function.Surjective (Pic.unitPull j) := by
  intro u
  haveI := isIntegral_of_isOpenImmersion j
  haveI := Projection.factorial_stalk p
  obtain ⟨g,hg⟩ := CurveMap.generic_lift j
  have hr := on_open g j hg u
  have ha (t : X) : unitValue g u ∈ Regular t := by
    apply regular_detect
    intro r hp
    obtain ⟨x,hx⟩ := h _ (prime_codim hp)
    rw [← hx]
    exact hr.regular x
  obtain ⟨v,hv⟩ := Divisor.realize (𝟙 X) ha
  have ht := hv.pull j
  rw [Category.comp_id] at ht
  exact ⟨v,ht.unique hr⟩

theorem first_large [NoetherianSpace X]
    (hd : topologicalKrullDim X = ↑(l+1+1))
    (hz : topologicalKrullDim ((Set.range j)ᶜ : Set X) ≤ l)
    (hn : 0 < n) (hv : Subsingleton (H X n 1)) :
    Subsingleton (H Y n 1) := by
  haveI := power_epi p hn
  haveI := power_epi (j ≫ p) hn
  have hj := line_bijective p j hd hz
  have h (u : H Y n 1) : u = 0 := by
    have hc : kummerMap Y n 1 u = 0 := by
      obtain ⟨a,ha⟩ := hj.2 (kummerMap Y n 1 u)
      have ht : n • a = 0 := by
        apply hj.1
        rw [map_nsmul,map_zero,ha]
        exact (kummer_image_iff _ n 1 _).mp ⟨u,rfl⟩
      obtain ⟨c,rfl⟩ := (kummer_image_iff _ n 1 _).mpr ht
      rw [hv.elim c 0,map_zero,map_zero] at ha
      exact ha.symm
    obtain ⟨c,hc⟩ := Ext.covariant_sequence_exact₁ (integers Y) (Pic.power_exact n) u
      hc (show 0 + 1 = 1 from rfl)
    obtain ⟨z,rfl⟩ := Ext.addEquiv₀.symm.surjective c
    obtain ⟨b,rfl⟩ := ComparisonTheory.TopSurface.map_of_unit_surjective Y z
    obtain ⟨a,rfl⟩ := units_surjective p j (codimension_open p j hd hz) b
    change ComparisonTheory.Trace.kummer n (Pic.unitPull j a) = u at hc
    rw [← hc,← ComparisonTheory.Trace.kummer_pull,hv.elim (ComparisonTheory.Trace.kummer n a) 0,map_zero]
  exact ⟨fun u v => (h u).trans (h v).symm⟩

end
end ConjectureE.BrauerGeometry.Trace
