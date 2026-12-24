import ConjectureE.Gabber.GrothendieckRealisation

/-! # Clearing denominators of inverse module maps at a prime -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι J : Type}

open scoped TensorProduct
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {d r m n : ℕ}

/-- A pair of maps inverse up to a common scalar. -/
def Factors (A B : FinProj R) (a : R) : Prop :=
  ∃ (f : A →ₗ[R] B) (g : B →ₗ[R] A),
    g.comp f = a • LinearMap.id ∧ f.comp g = a • LinearMap.id

theorem localized_comp (D : Submonoid R) (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    LocalizedModule.map D (g.comp f) = (LocalizedModule.map D g).comp (LocalizedModule.map D f) := by
  ext m
  induction m with
  | _ y s => simp [LocalizedModule.map_mk]

attribute [local instance] Module.finitePresentation_of_projective

theorem clear_inverse (A B : FinProj R) (D : Submonoid R)
    (u : LocalizedModule D A ≃ₗ[Localization D] LocalizedModule D B)
    (f : A →ₗ[R] B) (g : B →ₗ[R] A) (s t : D)
    (hs : s.val • u.toLinearMap = LocalizedModule.map D f)
    (ht : t.val • u.symm.toLinearMap = LocalizedModule.map D g) :
    ∃ c : D, c.val • g.comp f = c.val • ((s.val*t.val) • LinearMap.id) := by
  have he : LocalizedModule.map D (g.comp f) =
      LocalizedModule.map D ((s.val*t.val) • LinearMap.id) := by
    rw [localized_comp,← hs,← ht,map_smul,LocalizedModule.map_id]
    ext x
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.map_smul_of_tower]
    simp [smul_smul,mul_comm]
  obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_iff_exists D (LocalizedModule.map D)).mp he
  exact ⟨c,hc⟩

theorem factor_of_localized (A B : FinProj R) (D : Submonoid R)
    (u : LocalizedModule D A ≃ₗ[Localization D] LocalizedModule D B) :
    ∃ a : D, Factors A B a.val := by
  obtain ⟨⟨f,s⟩,hs⟩ := IsLocalizedModule.surj D (LocalizedModule.map D) u.toLinearMap
  obtain ⟨⟨g,t⟩,ht⟩ := IsLocalizedModule.surj D (LocalizedModule.map D) u.symm.toLinearMap
  obtain ⟨c,hc⟩ := clear_inverse A B D u f g s t hs ht
  obtain ⟨b,hb⟩ := clear_inverse B A D u.symm g f t s ht hs
  refine ⟨b*c*(s*t), (b.val*c.val) • f,g,?_,?_⟩
  · rw [LinearMap.comp_smul,mul_smul,hc]
    simp only [Submonoid.coe_mul,smul_smul,mul_assoc]
  · rw [LinearMap.smul_comp,mul_comm b.val,mul_smul,hb]
    simp only [Submonoid.coe_mul,smul_smul,mul_comm,mul_left_comm]

theorem factor_at_prime (A B : FinProj R) (p : PrimeSpectrum R)
    (he : rankAtStalk A p = rankAtStalk B p) :
    ∃ a : R, a ∉ p.asIdeal ∧ Factors A B a := by
  haveI : Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl A) :=
    mem_freeLocus.mp (by rw [freeLocus_eq_univ]; trivial)
  haveI : Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl B) :=
    mem_freeLocus.mp (by rw [freeLocus_eq_univ]; trivial)
  obtain ⟨a,ha⟩ := factor_of_localized A B p.asIdeal.primeCompl
    (LinearEquiv.ofFinrankEq _ _ he)
  exact ⟨a.val,a.property,ha⟩

end
end ConjectureE.Gabber
