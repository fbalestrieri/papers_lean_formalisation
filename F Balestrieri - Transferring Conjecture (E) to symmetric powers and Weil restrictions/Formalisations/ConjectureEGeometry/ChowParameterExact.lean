import ConjectureEGeometry.ChowParameterEuler

/-! # Additivity of the parameter Euler characteristic

The snake lemma for multiplication by t gives six consecutive kernel and
cokernel modules. Additivity of finite length along their images implies
additivity of the signed difference.
-/
open LinearMap
namespace ConjectureEGeometry.PrincipalBaseChange
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {R : Type u} [CommRing R] (t : R)
variable {L M N : Type v} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private abbrev K (M : Type v) [AddCommGroup M] [Module R M] := ker (times t M)
private abbrev Q (M : Type v) [AddCommGroup M] [Module R M] := M ⧸ range (times t M)
private abbrev π (M : Type v) [AddCommGroup M] [Module R M] := (range (times t M)).mkQ

private def onKernel (f : L →ₗ[R] M) : K t L →ₗ[R] K t M :=
  (f.comp (K t L).subtype).codRestrict _ (fun x => (f.map_smul t x.val).symm.trans (congrArg f x.property |>.trans f.map_zero))

private def onQuotient (f : L →ₗ[R] M) : Q t L →ₗ[R] Q t M :=
  (range (times t L)).mapQ (range (times t M)) f (by rintro _ ⟨x, rfl⟩; exact ⟨f x, (f.map_smul t x).symm⟩)

private theorem kernel_exact (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hf : Function.Injective f) (ex : Function.Exact f g) :
    Function.Exact (onKernel t f) (onKernel t g) := by
  intro x
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := (ex x.val).mp (congrArg Subtype.val hx)
    have htz : t • z = 0 := hf (by rw [map_smul, hz, map_zero]; exact x.property)
    exact ⟨⟨z, htz⟩, Subtype.ext hz⟩
  · rintro ⟨z, rfl⟩
    exact Subtype.ext ((ex (f z.val)).mpr ⟨_,rfl⟩)

private theorem quotient_surjective (g : M →ₗ[R] N) (hg : Function.Surjective g) : Function.Surjective (onQuotient t g) := by
  intro x
  obtain ⟨n, rfl⟩ := (range (times t N)).mkQ_surjective x
  obtain ⟨m, rfl⟩ := hg n
  exact ⟨(π t M) m, rfl⟩

private theorem quotient_exact (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hg : Function.Surjective g) (ex : Function.Exact f g) :
    Function.Exact (onQuotient t f) (onQuotient t g) := by
  intro x
  obtain ⟨x,rfl⟩ := (range (times t M)).mkQ_surjective x
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨y,rfl⟩ := hg z
    have hgxy : g (x - t • y) = 0 := by rw [map_sub, map_smul]; exact sub_eq_zero.mpr hz.symm
    obtain ⟨w, hw⟩ := (ex _).mp hgxy
    refine ⟨(π t L) w, (Submodule.Quotient.eq _).mpr ?_⟩
    refine ⟨-y, ?_⟩
    change t • -y = f w - x
    rw [hw, smul_neg]; abel
  · rintro ⟨w, hw⟩
    rw [← hw]
    obtain ⟨w,rfl⟩ := (range (times t L)).mkQ_surjective w
    change (π t N) (g (f w)) = 0
    rw [(ex (f w)).mpr ⟨w,rfl⟩, map_zero]

private abbrev lz (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] : ℤ :=
  (Module.length R M).toNat

private theorem image_lengths (f : L →ₗ[R] M) (g : M →ₗ[R] N) (ex : Function.Exact f g)
    (fin : IsFiniteLength R M) : lz R M = lz R (range f) + lz R (range g) := by
  have gsur : Function.Surjective g.rangeRestrict := g.surjective_rangeRestrict
  have h := Module.length_eq_add_of_exact (ker g).subtype g.rangeRestrict (Submodule.subtype_injective _) gsur
    (by intro x; exact (show g.rangeRestrict x = 0 ↔ g x = 0 from Subtype.ext_iff).trans (g.exact_subtype_ker_map x))
  have small := Module.length_ne_top_iff.mpr (IsFiniteLength.of_injective fin (Submodule.subtype_injective (ker g)))
  have small' := Module.length_ne_top_iff.mpr (IsFiniteLength.of_surjective fin gsur)
  change ((Module.length R M).toNat : ℤ) = _ + _
  rw [h, ENat.toNat_add small small', Nat.cast_add, ex.linearMap_ker_eq]

/-- Additivity for any short exact sequence of finite modules; embedded
associated primes are allowed. -/
theorem parameterEuler_add [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [Module.Finite R L] [Module.Finite R M] [Module.Finite R N] (ht : t ∈ nonZeroDivisors R)
    (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hf : Function.Injective f) (hg : Function.Surjective g) (ex : Function.Exact f g) :
    parameterEuler R t M = parameterEuler R t L + parameterEuler R t N := by
  have h₁ : f.comp (times t L) = (times t M).comp f := LinearMap.ext (fun x => f.map_smul t x)
  have h₂ : g.comp (times t M) = (times t N).comp g := LinearMap.ext (fun x => g.map_smul t x)
  let δ := SnakeLemma.δ' _ _ _ f g ex f g ex h₁ h₂ (K t N).subtype (exact_subtype_ker_map _)
    (π t L) (exact_map_mkQ_range _) hg hf
  have e₂ : Function.Exact (onKernel t g) δ := SnakeLemma.exact_δ'_right _ _ _ f g ex f g ex h₁ h₂
    (K t M).subtype (exact_subtype_ker_map _) (K t N).subtype (exact_subtype_ker_map _)
    (π t L) (exact_map_mkQ_range _) hg hf _ rfl (Submodule.subtype_injective _)
  have e₃ : Function.Exact δ (onQuotient t f) := SnakeLemma.exact_δ'_left _ _ _ f g ex f g ex h₁ h₂
    (K t N).subtype (exact_subtype_ker_map _) (π t L) (exact_map_mkQ_range _) (π t M) (exact_map_mkQ_range _)
    hg hf _ rfl (Submodule.mkQ_surjective _)
  have h₁' := image_lengths _ _ (kernel_exact t f g hf ex) (parameterKernel_finiteLength R t M ht)
  have h₂' := image_lengths _ _ e₂ (parameterKernel_finiteLength R t N ht)
  have h₃' := image_lengths _ _ e₃ (parameterCokernel_finiteLength R t L ht)
  have h₄' := image_lengths _ _ (quotient_exact t f g hg ex) (parameterCokernel_finiteLength R t M ht)
  have inj : Function.Injective (onKernel t f) := fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he))
  have first : lz R (range (onKernel t f)) = lz R (K t L) :=
    congrArg (fun z : ℕ∞ => (z.toNat : ℤ)) (LinearEquiv.ofInjective (onKernel t f) inj).length_eq.symm
  have onto := quotient_surjective t g hg
  have last : lz R (range (onQuotient t g)) = lz R (Q t N) := by
    rw [range_eq_top.mpr onto]
    exact congrArg (fun z : ℕ∞ => (z.toNat : ℤ)) (Submodule.topEquiv (R := R) (M := Q t N)).length_eq
  change lz R (Q t M) - lz R (K t M) = lz R (Q t L) - lz R (K t L) + (lz R (Q t N) - lz R (K t N))
  dsimp only [Q, K] at h₁' h₂' h₃' h₄' first last ⊢
  omega

end
end ConjectureEGeometry.PrincipalBaseChange
