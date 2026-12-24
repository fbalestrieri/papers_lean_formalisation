import ConjectureEGeometry.PrincipalBaseChangeStalks

/-! # Cokernel lengths under finite-colength inclusions

An injective endomorphism preserving a submodule of finite colength has the
same cokernel length as its restriction. This follows by applying additivity
to both composites with the inclusion.
-/
namespace ConjectureEGeometry.PrincipalBaseChange
open LinearMap
noncomputable section

variable {R : Type*} [CommRing R]

private theorem length_coker_comp {L M N : Type*} [AddCommGroup L] [Module R L]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hg : Function.Injective g) :
    Module.length R (N ⧸ range (g.comp f)) =
      Module.length R (M ⧸ range f) + Module.length R (N ⧸ range g) := by
  let j := (range f).mapQ (range (g.comp f)) g (by rintro _ ⟨x, rfl⟩; exact ⟨x,rfl⟩)
  let π := Submodule.factor (show range (g.comp f) ≤ range g from fun _ ⟨x, hx⟩ => ⟨f x, hx⟩)
  apply Module.length_eq_add_of_exact j π _ (Submodule.factor_surjective _) _
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    obtain ⟨x, rfl⟩ := (range f).mkQ_surjective x
    change Submodule.Quotient.mk (p := range (g.comp f)) (g x) = 0 at h
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, hg hz⟩
  · intro x
    obtain ⟨x, rfl⟩ := (range (g.comp f)).mkQ_surjective x
    change Submodule.Quotient.mk (p := range g) x = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    · rintro ⟨y, e⟩
      obtain ⟨y, rfl⟩ := (range f).mkQ_surjective y
      change Submodule.Quotient.mk (p := range (g.comp f)) (g y) = Submodule.Quotient.mk x at e
      obtain ⟨v, hv⟩ := (Submodule.Quotient.eq _).mp e
      exact ⟨y - f v, by change g (f v) = g y - x at hv; rw [map_sub, hv]; abel⟩

/-- A finite-colength inclusion does not change the length of the quotient
by a commuting injective endomorphism. -/
theorem length_coker_of_finite_colength {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (i : M →ₗ[R] N) (hi : Function.Injective i)
    (finite : IsFiniteLength R (N ⧸ range i)) (a : M →ₗ[R] M) (b : N →ₗ[R] N)
    (hb : Function.Injective b) (commutes : i.comp a = b.comp i) :
    Module.length R (M ⧸ range a) = Module.length R (N ⧸ range b) := by
  apply ENat.add_left_injective_of_ne_top (Module.length_ne_top_iff.mpr finite)
  calc
    _ = Module.length R (N ⧸ range (i.comp a)) := (length_coker_comp a i hi).symm
    _ = Module.length R (N ⧸ range (b.comp i)) := by rw [commutes]
    _ = _ := (length_coker_comp i b hb).trans (add_comm _ _)

/-- Multiplication by `a` on an `R`-module. -/
abbrev times (a : R) (M : Type*) [AddCommGroup M] [Module R M] : M →ₗ[R] M :=
  a • LinearMap.id

end
end ConjectureEGeometry.PrincipalBaseChange
