import ConjectureE.Divisor.PointwiseUnits

/-! # Separating the zeros and poles of a rational function at a smooth point -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder
open scoped nonZeroDivisors
namespace ConjectureE.Divisor
open CurveMap Infinitesimal SheafLift UniqueFactorizationMonoid
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} [IsIntegral X] {x y : X}
    {a b : X.functionFieldˣ} {s t : Set X}

/-- Units at points of an open set that generalise the chosen point. -/
def unitsOver (x : X) (s : Set X) : Subgroup X.functionFieldˣ where
  carrier := {u | ∀ y ∈ s, y ⤳ x → u ∈ Regular y}
  one_mem' := fun y _ _ => (Regular y).one_mem
  mul_mem' := fun ha hb y h e => (Regular y).mul_mem (ha y h e) (hb y h e)
  inv_mem' := fun ha y h e => (Regular y).inv_mem (ha y h e)

/-- A prime element of the stalk gives a regular unit on every open
that misses its generic zero, locally at x. -/
theorem prime_over {r : X.presheaf.stalk x} (hr : Prime r)
    (hs : IsOpen s) (h : primePoint hr ∉ s)
    (e : a.val = algebraMap (X.presheaf.stalk x) X.functionField r) : a ∈ unitsOver x s := by
  intro y hy H
  have hu : IsUnit (X.presheaf.stalkSpecializes H r) := by
    by_contra hn
    have le : Ideal.span {r} ≤ (place H).asIdeal :=
      Ideal.span_singleton_le_iff_mem _ |>.mpr hn
    have hp : primePoint hr ⤳ center x (place H) := (center_le _ _).mpr le
    rw [center_place] at hp
    exact h (hp.mem_open hs hy)
  exact ⟨hu.unit, Units.ext ((form_spec H r).trans e.symm)⟩

theorem prime_test {r u v : X.presheaf.stalk x} (hr : Prime r)
    (h : a ∈ Regular (primePoint hr))
    (e : algebraMap (X.presheaf.stalk x) X.functionField u =
      a.val * algebraMap (X.presheaf.stalk x) X.functionField v) :
    r ∣ u ↔ r ∣ v := by
  obtain ⟨z, rfl⟩ := h
  let f := X.presheaf.stalkSpecializes (prime_spec hr)
  have he : f u = z.val * f v := by
    apply IsFractionRing.injective _ X.functionField
    rw [map_mul, form_spec, form_spec]
    exact e
  rw [← prime_nonunit hr u, ← prime_nonunit hr v]
  change ¬ IsUnit (f u) ↔ ¬ IsUnit (f v)
  rw [he, IsUnit.mul_iff, and_iff_right z.isUnit]

theorem regular_detect [UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (h : ∀ (r : X.presheaf.stalk x) (hr : Prime r), a ∈ Regular (primePoint hr)) :
    a ∈ Regular x := by
  obtain ⟨u, v, huv, e⟩ := IsFractionRing.exists_reduced_fraction (X.presheaf.stalk x) a.val
  rw [IsFractionRing.mk'_eq_div] at e
  have hv := mem_nonZeroDivisors_iff_ne_zero.mp v.property
  have hu : u ≠ 0 := by
    rintro rfl
    simp [a.ne_zero.symm] at e
  have H := (div_eq_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors v.property)).mp e
  have hu' : IsUnit u := by
    by_contra hn
    obtain ⟨r, hr, hru⟩ := WfDvdMonoid.exists_irreducible_factor hn hu
    have hp := irreducible_iff_prime.mp hr
    exact hp.not_unit (huv hru ((prime_test hp (h _ hp) H).mp hru))
  have hv' : IsUnit v.val := by
    by_contra hn
    obtain ⟨r, hr, hrv⟩ := WfDvdMonoid.exists_irreducible_factor hn hv
    have hp := irreducible_iff_prime.mp hr
    exact hp.not_unit (huv ((prime_test hp (h _ hp) H).mpr hrv) hrv)
  refine ⟨hu'.unit / hv'.unit, Units.ext ?_⟩
  rw [map_div, Units.val_div_eq_div_val]
  exact e

variable [UniqueFactorizationMonoid (X.presheaf.stalk x)]

theorem separate_element (hs : IsOpen s) (ht : IsOpen t)
    {u : X.presheaf.stalk x}
    (h : ∀ (r : X.presheaf.stalk x) (hr : Prime r), r ∣ u → primePoint hr ∉ s ∩ t)
    (hu : a.val = algebraMap (X.presheaf.stalk x) X.functionField u) :
    a ∈ unitsOver x s ⊔ unitsOver x t := by
  let i := algebraMap (X.presheaf.stalk x) X.functionField
  induction u using UniqueFactorizationMonoid.induction_on_prime generalizing a with
  | h₁ => exact (a.ne_zero (hu.trans (map_zero _))).elim
  | h₂ u he =>
    have H : a ∈ Regular x := ⟨he.unit, Units.ext hu.symm⟩
    exact Subgroup.mem_sup.mpr ⟨a, fun _ _ h' => regular_spec h' H, 1, one_mem _, mul_one _⟩
  | h₃ u p _ hp ih =>
    let z := Units.mk0 (i p) ((map_ne_zero_iff i (IsFractionRing.injective _ _)).mpr hp.ne_zero)
    have hz : z ∈ unitsOver x s ⊔ unitsOver x t := by
      by_cases e : primePoint hp ∈ s
      · have ht' : primePoint hp ∉ t := fun ht' =>
          h _ hp (dvd_mul_right _ _) ⟨e, ht'⟩
        exact Subgroup.mem_sup.mpr ⟨1, one_mem _, z, prime_over hp ht ht' rfl, one_mul _⟩
      · exact Subgroup.mem_sup.mpr ⟨z, prime_over hp hs e rfl, 1, one_mem _, mul_one _⟩
    have hw : (a / z).val = i u := by
      rw [Units.val_div_eq_div_val, div_eq_iff z.ne_zero, hu, map_mul, mul_comm]
      rfl
    have hb := ih (fun r hr hd => h r hr (dvd_mul_of_dvd_right hd _)) hw
    simpa using mul_mem hb hz

/-- A rational function invertible on the overlap near x factors
as the product of two functions invertible on the respective patches. -/
theorem separate_units (hs : IsOpen s) (ht : IsOpen t)
    (h : a ∈ unitsOver x (s ∩ t)) : a ∈ unitsOver x s ⊔ unitsOver x t := by
  obtain ⟨u, v, huv, e⟩ := IsFractionRing.exists_reduced_fraction (X.presheaf.stalk x) a.val
  rw [IsFractionRing.mk'_eq_div] at e
  let i := algebraMap (X.presheaf.stalk x) X.functionField
  have hv : i v.val ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors v.property
  have H := (div_eq_iff hv).mp e
  have hu : i u ≠ 0 := H.symm ▸ mul_ne_zero a.ne_zero hv
  let U := Units.mk0 _ hu
  let V := Units.mk0 _ hv
  have H₁ : U ∈ unitsOver x s ⊔ unitsOver x t := by
    refine separate_element (u := u) hs ht ?_ rfl
    intro r hr hr' hm
    exact hr.not_unit (huv hr'
      ((prime_test hr (h _ hm (prime_spec hr)) H).mp hr'))
  have H₂ : V ∈ unitsOver x s ⊔ unitsOver x t := by
    refine separate_element (u := v.val) hs ht ?_ rfl
    intro r hr hr' hm
    exact hr.not_unit (huv ((prime_test hr (h _ hm (prime_spec hr)) H).mpr hr') hr')
  rw [show a = U / V by
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    exact e.symm]
  exact div_mem H₁ H₂

end
end ConjectureE.Divisor
