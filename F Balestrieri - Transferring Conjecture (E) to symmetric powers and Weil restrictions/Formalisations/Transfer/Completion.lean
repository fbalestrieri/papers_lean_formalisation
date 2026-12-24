import Transfer.Representatives

/-!
# From finite approximation to a single global lift

For each prime ℓ, choose an exponent e of the Brauer group modulo constants.
Approximation modulo ℓe and division in degree zero make the local error
divisible by ℓ in the Brauer–Manin kernel.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) [IsProper p]

/-- The approximation hypothesis in Proposition 4.4. -/
def CycleApproximation : Prop :=
  ∀ (d : ℤ) (n : ℕ), 0 < n → ∀ S : Set (Place k), S.Finite →
    ∀ z, OrthogonalCycles p d z →
      ∃ a : CH0 p, CH0.degree p a = d ∧
        ∀ v ∈ S, ModN.mkQ n (localization p v a) = ModN.mkQ n (localClass p v (z v))

/-- The degree criterion upgrades finite approximation to simultaneous
approximation at every place for a single fixed modulus. -/
theorem match_all_places [Nonempty X] (app : CycleApproximation p)
    {n : ℕ} (hn : 0 < n) (good : DegreeOutside p n)
    (x : ∀ v, Local p v) (hx : x ∈ ordinaryKernel p) :
    ∃ a : CH0 p, ∀ v, (degrees p).Lifts v (x v - localization p v a) 0 ∧
      ModN.mkQ n (x v) = ModN.mkQ n (localization p v a) := by
  obtain ⟨S,hS,H⟩ := good
  obtain ⟨d,z,⟨hd,hz⟩,rfl⟩ := cycles_of_kernel p x hx
  obtain ⟨a,ha,happ⟩ := app d n hn S hS z ⟨hd,hz⟩
  refine ⟨a,fun v => ?_⟩
  have he := lifts_sub p v (localClass_lifts p v (z v)) (localization_lifts p a v)
  rw [ha,hd,sub_self] at he
  refine ⟨he,?_⟩
  by_cases hv : v ∈ S
  · exact (happ v hv).symm
  obtain ⟨fin,inj⟩ := H v hv
  apply inj
  have h : deg p v fin (cycleClasses p z v - localization p v a) = 0 := he.1 fin
  rw [map_sub] at h
  rw [reduceMap_mkQ,reduceMap_mkQ,sub_eq_zero.mp h]

/-- Proposition 4.4 with the precise local degree input isolated.
Only the ground-field Brauer quotient needs to be finite in this step. -/
theorem completion_of_degree_outside [Nonempty X] [Finite (ModuloConstants p)]
    (good : ∀ n : ℕ, 0 < n → DegreeOutside p n) (app : CycleApproximation p) :
    ConjectureEExact p := by
  apply (prime_reduction p).mpr
  intro l hl x hx
  obtain ⟨e,he,kill⟩ := exists_exponent p
  have hn := Nat.mul_pos hl.pos he
  obtain ⟨a,ha⟩ := match_all_places p app hn (good _ hn) x hx
  choose w hw hdiv using fun v =>
    divide_zero p v hn _ (ha v).1 ((mkQ_eq_iff _ _ _).mp (ha v).2)
  have h : e • w ∈ ordinaryKernel p :=
    kernel_of_local_zero p local_line (canonical k) (finite_evaluation p) _
      (fun v => local_kill p local_line kill v _ (hw v))
  exact ⟨a,e • w,h,by rw [← mul_smul]; exact funext hdiv⟩

end
end ConjectureE.Transfer
