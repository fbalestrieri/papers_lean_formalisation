import ConjectureE.Gabber.OpenPair

/-! # Clearing denominators in cartesian modules -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open scoped TensorProduct
open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {M N P Q : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module T P] [AddCommGroup Q] [Module A Q]

namespace Cartesian

variable {σ : R →+* S} {f : M → N}

theorem clear (x : R) [Algebra R S] [IsLocalization.Away x S]
    (h : Cartesian (algebraMap R S) f) (y : N) :
    ∃ (i : ℕ) (m : M), (algebraMap R S x)^i • y = f m := by
  letI := Module.compHom N (algebraMap R S)
  haveI := h.localized x
  obtain ⟨⟨m,⟨s,i,hi⟩⟩,he⟩ := IsLocalizedModule.surj (Submonoid.powers x) h.lin.linear y
  subst s
  exact ⟨i,m,by rw [← map_pow]; exact he⟩

theorem clear_eq (x : R) [Algebra R S] [IsLocalization.Away x S]
    (h : Cartesian (algebraMap R S) f) {m m' : M} (e : f m = f m') :
    ∃ i : ℕ, x^i • m = x^i • m' := by
  letI := Module.compHom N (algebraMap R S)
  haveI := h.localized x
  obtain ⟨⟨s,i,hi⟩,he⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers x)
    (f := h.lin.linear) (x₁ := m) (x₂ := m') e
  subst s
  exact ⟨i,he⟩

theorem of_clear (x : R) [Algebra R S] [IsLocalization.Away x S]
    (h : LinearOver (algebraMap R S) f)
    (hs : ∀ y, ∃ (i : ℕ) (m : M), (algebraMap R S x)^i • y = f m)
    (he : ∀ m m', f m = f m' → ∃ i : ℕ, x^i • m = x^i • m') :
    Cartesian (algebraMap R S) f := by
  letI := Module.compHom N (algebraMap R S)
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  apply (compare rfl h.linear).mpr
  apply (isLocalizedModule_iff_isBaseChange (Submonoid.powers x) S _).mp
  constructor
  · intro s
    apply (Module.End.isUnit_iff _).mpr
    exact (IsLocalization.map_units S s).smul_bijective (β := N)
  · intro y
    obtain ⟨i,m,hm⟩ := hs y
    rw [← map_pow] at hm
    exact ⟨(m,⟨x^i,i,rfl⟩),hm⟩
  · intro m m' hm
    obtain ⟨i,hi⟩ := he m m' hm
    exact ⟨⟨x^i,i,rfl⟩,hi⟩

end Cartesian

end
end ConjectureE.Gabber
