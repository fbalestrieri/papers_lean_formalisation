import ConjectureE.Gabber.TwoOpenRank

/-! # Testing the scalar extension property on a pair of principal opens -/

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

variable {M N P Q : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]

namespace Cartesian

theorem localized [Algebra R S] (x : R) [IsLocalization.Away x S]
    [Module S N] {f : M → N} (h : Cartesian (algebraMap R S) f) :
    letI := Module.compHom N (algebraMap R S)
    IsLocalizedModule (Submonoid.powers x) h.lin.linear := by
  letI := Module.compHom N (algebraMap R S)
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (isLocalizedModule_iff_isBaseChange _ S _).mpr ((compare rfl h.lin.linear).mp h)

theorem local_bijective (x : R) [Algebra R S] [IsLocalization.Away x S]
    [Module R N] [Module S P] {g : N → P} (hg : Cartesian (algebraMap R S) g)
    (u : M →ₗ[R] N) (h : Cartesian (algebraMap R S) (g ∘ u)) :
    Function.Bijective (LocalizedModule.map (Submonoid.powers x) u) := by
  letI := Module.compHom P (algebraMap R S)
  haveI := hg.localized x
  haveI := h.localized x
  apply (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective h.lin.linear
    hg.lin.linear).mp
  have he : IsLocalizedModule.map (Submonoid.powers x) h.lin.linear hg.lin.linear u =
      LinearMap.id := by
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers x) h.lin.linear hg.lin.linear
    exact LinearMap.ext fun m => IsLocalizedModule.map_apply (Submonoid.powers x) h.lin.linear hg.lin.linear u m
  rw [he]
  exact Function.bijective_id

theorem reflect_pair [Module S N] {σ : R →+* S} {x y : S} (h : IsUnit (x+y))
    [Module (Localization.Away x) P] [Module (Localization.Away y) Q]
    {g : N → P} {i : N → Q} (hg : Cartesian (algebraMap S (Localization.Away x)) g)
    (hi : Cartesian (algebraMap S (Localization.Away y)) i)
    {f : M → N} (hf : LinearOver σ f)
    (hx : Cartesian ((algebraMap S (Localization.Away x)).comp σ) (g ∘ f))
    (hy : Cartesian ((algebraMap S (Localization.Away y)).comp σ) (i ∘ f)) :
    Cartesian σ f := by
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let u := LinearMap.liftBaseChange S hf.linear
  have he (m : M) : u ((1 : S) ⊗ₜ[R] m) = f m := by
    unfold u
    rw [LinearMap.liftBaseChange_tmul,one_smul]
    rfl
  have hc {V L : Type} [CommRing V] [Algebra S V] [AddCommGroup L] [Module V L]
      {j : N → L} (hj : Cartesian (algebraMap S V) j)
      (hjf : Cartesian ((algebraMap S V).comp σ) (j ∘ f)) :
      Cartesian (algebraMap S V) (j ∘ u) := by
    have hl : LinearOver (algebraMap S V) (j ∘ u) :=
      ⟨fun a b => by simp [hj.lin.add],fun s a => by simp [hj.lin.smul]⟩
    apply (tensor R S M).of_comp hl
    have e : (j ∘ u) ∘ (fun m : M => (1 : S) ⊗ₜ[R] m) = j ∘ f :=
      funext fun m => congrArg j (he m)
    rw [e]
    exact hjf
  have hu : Function.Bijective u := by
    apply bijective_of_localized_span _ (span_pair h)
    rintro ⟨r,hr⟩
    rcases (show r = x ∨ r = y by simpa using hr) with rfl|rfl
    · exact local_bijective _ hg u (hc hg hx)
    · exact local_bijective _ hi u (hc hi hy)
  exact ⟨hf,IsBaseChange.of_equiv (LinearEquiv.ofBijective u hu) he⟩
end Cartesian

end
end ConjectureE.Gabber
