import ConjectureE.SheafLift.PrimeFirst

/-! # Torsion in the geometric Picard group and arbitrary Kummer coefficients -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X : Scheme.{0}} {n : ℕ}

theorem power_epi [CharZero k] (p : X ⟶ space k) (hn : 0 < n) :
    Epi (n • 𝟙 (multiplicativeGroup X)) := by
  apply epi_power_multiplicativeGroup
  have hu : IsUnit (n : k) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
  simpa only [map_natCast] using hu.map (scalar p)

theorem geometric_picard_torsion_free [NumberField k] (p : X ⟶ space k) [Smooth p] [IsProper p]
    [GeometricallyIntegral p] (fin : FiniteOverExtensions p) (hn : 0 < n)
    (b : Sheaf.H.{0} (multiplicativeGroup (geometricSpace p)) 1) (hb : n • b = 0) : b = 0 := by
  induction n using Nat.recOnMul generalizing b with
  | zero => omega
  | one => simpa using hb
  | prime l hl =>
    haveI := power_epi (geometricStructure p) hl.pos
    obtain ⟨c,rfl⟩ := (kummer_image_iff _ l 1 b).mpr hb
    rw [(prime_first p fin hl).elim c 0,map_zero]
  | mul a d ha hd =>
    rw [mul_smul] at hb
    exact hd (Nat.pos_of_mul_pos_left hn) b (ha (Nat.pos_of_mul_pos_right hn) _ hb)

theorem units_divisible [IsAlgClosed k] (p : X ⟶ space k) [IsProper p] [AlgebraicGeometry.IsIntegral X]
    (hn : 0 < n) (u : Γ(X,⊤)ˣ) : ∃ t : Γ(X,⊤)ˣ, t ^ n = u := by
  obtain ⟨a,ha⟩ := scalar_closed p u.val
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  have he : (scalar p b)^n = u.val := by rw [← map_pow,hb,ha]
  have hu : IsUnit (scalar p b) := (isUnit_pow_iff hn.ne').mp (by rw [he]; exact u.isUnit)
  exact ⟨hu.unit,Units.ext (by rw [Units.val_pow_eq_pow_val,hu.unit_spec,he])⟩

theorem global_divisible [IsAlgClosed k] (p : X ⟶ space k) [IsProper p] [AlgebraicGeometry.IsIntegral X]
    (hn : 0 < n) (f : integers X ⟶ multiplicativeGroup X) :
    ∃ g : integers X ⟶ multiplicativeGroup X, g ≫ (n • 𝟙 _) = f := by
  obtain ⟨u,hu⟩ := (sectionsUnits (Brauer.topTest X)).surjective (sections _ f)
  obtain ⟨t,ht⟩ := units_divisible p hn u.toMul
  let g := (sections (multiplicativeGroup X)).symm (sectionsUnits _ (Additive.ofMul t))
  refine ⟨g,(sections _).injective ?_⟩
  have H : n • Additive.ofMul t = u := congrArg Additive.ofMul ht
  rw [Preadditive.comp_nsmul,Category.comp_id,map_nsmul]
  unfold g
  rw [AddEquiv.apply_symm_apply,← map_nsmul]
  exact (congrArg (sectionsUnits (Brauer.topTest X)) H).trans hu

theorem kummer_one_kernel [CharZero k] [IsAlgClosed k]
    (p : X ⟶ space k) [IsProper p] [AlgebraicGeometry.IsIntegral X]
    (hn : 0 < n) (x : Sheaf.H.{0} (rootsOfUnity X n) 1) (hx : kummerMap X n 1 x = 0) : x = 0 := by
  let α := n • 𝟙 (multiplicativeGroup X)
  haveI : Epi α := power_epi p hn
  let S := ShortComplex.mk (kernel.ι α) α (kernel.condition α)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel α }
  obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₁ (integers X) hS x hx (zero_add 1)
  obtain ⟨f,rfl⟩ := Ext.addEquiv₀.symm.surjective z
  obtain ⟨g,hg⟩ := global_divisible p hn f
  change (Ext.mk₀.{0} f).comp hS.extClass (zero_add 1) = x at hz
  have he : g ≫ S.g = f := hg
  rw [← hz,← he,← Ext.mk₀_comp_mk₀,Ext.comp_assoc_of_second_deg_zero,hS.comp_extClass,Ext.comp_zero]

theorem finite_brauer_first [NumberField k] (p : X ⟶ space k) [Smooth p] [IsProper p]
    [GeometricallyIntegral p] (fin : FiniteOverExtensions p) (hn : 0 < n) : FirstZero p n := by
  haveI : IsIntegral (geometricSpace p) :=
    GeometricallyIntegral.geometrically_isIntegral (f := p)
      (fieldExtensionMap (AlgebraicClosure k)) _ _ (IsPullback.of_hasPullback ..)
  haveI : IsProper (geometricStructure p) :=
    inferInstanceAs (IsProper (pullback.snd p (fieldExtensionMap (AlgebraicClosure k))))
  haveI := power_epi (geometricStructure p) hn
  have H (x : Sheaf.H.{0} (rootsOfUnity (geometricSpace p) n) 1) : x = 0 := by
    apply kummer_one_kernel (geometricStructure p) hn
    exact geometric_picard_torsion_free p fin hn _ ((kummer_image_iff _ n 1 _).mp ⟨x,rfl⟩)
  exact ⟨fun x y => (H x).trans (H y).symm⟩

end
end ConjectureE.SheafLift
