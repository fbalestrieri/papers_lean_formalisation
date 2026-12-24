import ConjectureE.GeometricCohomology.Restriction.StableUnramified

/-! # Étaleness of the finite algebra where both obstructions vanish -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open scoped KaehlerDifferential
variable {S T A B : Type} [CommRing S] [CommRing T] [CommRing A] [CommRing B]
  [Algebra S A] [Algebra S T] [Algebra T B] [Algebra S B] [IsScalarTower S T B]
  [Algebra A B] [IsScalarTower S A B]

theorem finite_projective_of_unit {r : T} (hr : IsUnit r) (h : FactorsFree T B r) :
    Module.Finite T B ∧ Module.Projective T B := by
  obtain ⟨d,u,v,hu⟩ := h
  obtain ⟨s,hs⟩ := hr.exists_left_inv
  let i : B →ₗ[T] (Fin d → T) := LinearMap.pi u
  let j : (Fin d → T) →ₗ[T] B := s • ∑ a, (LinearMap.proj a).smulRight (v a)
  have he (b : B) : j (i b) = b := by
    simp only [i,j,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,
      LinearMap.proj_apply,LinearMap.pi_apply,← hu,← mul_smul,hs,one_smul]
  exact ⟨Module.Finite.of_surjective j (fun b => ⟨_,he b⟩),
    Module.Projective.of_split i j (LinearMap.ext he)⟩

theorem scalar_multiple (x : S) (B T : Type) [CommRing B] [CommRing T] [Algebra A B]
    [Algebra S B] [Algebra S T] [Algebra T B] [IsScalarTower S A B] [IsScalarTower S T B]
    [IsLocalization.Away (algebraMap S A x) B] (b : B) :
    ∃ (n : ℕ) (a : A), (algebraMap S T x)^n • b = algebraMap A B a := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (algebraMap S A x) b
  refine ⟨n,a,?_⟩
  rw [Algebra.smul_def,map_pow,← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply S A B,mul_comm,ha]

theorem local_factor (x : S) [IsLocalization.Away x T]
    [IsLocalization.Away (algebraMap S A x) B] {r : S} (h : FactorsFree S A r) :
    FactorsFree T B (algebraMap S T r) := by
  obtain ⟨d,u,v,hu⟩ := h
  let f := (IsScalarTower.toAlgHom S A B).toLinearMap
  let g := Algebra.linearMap S T
  haveI : IsLocalizedModule (Submonoid.powers x) f := by
    apply isLocalizedModule_iff_isLocalization.mpr
    rw [Algebra.algebraMapSubmonoid,Submonoid.map_powers]
    infer_instance
  let l := IsLocalizedModule.mapExtendScalars (Submonoid.powers x) f g T
  have hl (i : Fin d) (a : A) : l (u i) (f a) = g (u i a) :=
    IsLocalizedModule.map_apply (Submonoid.powers x) f g _ _
  refine ⟨d,fun i => l (u i),fun i => f (v i),fun b => ?_⟩
  obtain ⟨n,a,ha⟩ := scalar_multiple (A := A) x B T b
  change _ = f a at ha
  apply ((IsLocalization.Away.algebraMap_isUnit x (S := T)).pow n).smul_left_cancel.mp
  rw [smul_comm,ha,IsScalarTower.algebraMap_smul,← map_smul,hu,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_assoc,← map_smul (l (u i)),ha,hl,map_smul]
  exact (IsScalarTower.algebraMap_smul T _ _).symm

theorem local_unramified (x : S) [IsLocalization.Away x T]
    [IsLocalization.Away (algebraMap S A x) B] {r : S} (hr : IsUnit (algebraMap S T r))
    (h : r ∈ unramifiedIdeal S A) : Algebra.FormallyUnramified T B := by
  let D := KaehlerDifferential.D T B
  let d := (D.restrictScalars S).compAlgebraMap A
  have H (a : A) : D (algebraMap A B a) = 0 := by
    have H := congrArg d.liftKaehlerDifferential
      (Module.mem_annihilator.mp h (KaehlerDifferential.D S A a))
    rw [← IsScalarTower.algebraMap_smul A,map_smul,Derivation.liftKaehlerDifferential_comp_D,
      map_zero,IsScalarTower.algebraMap_smul,← IsScalarTower.algebraMap_smul T] at H
    exact hr.smul_left_cancel.mp (H.trans (smul_zero _).symm)
  have he (b : B) : D b = 0 := by
    obtain ⟨n,a,ha⟩ := scalar_multiple (A := A) x B T b
    apply ((IsLocalization.Away.algebraMap_isUnit x (S := T)).pow n).smul_left_cancel.mp
    have hb := congrArg D.toLinearMap ha
    rw [LinearMap.map_smul] at hb
    rw [smul_zero]
    exact hb.trans (H a)
  have hz (y : Ω[B⁄T]) : y = 0 := by
    have hy : y ∈ Submodule.span B (Set.range D) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b,rfl⟩ := hy; exact he b
    | zero => rfl
    | add a b _ _ ha hb => rw [ha,hb,zero_add]
    | smul a b _ hb => rw [hb,smul_zero]
  exact ⟨⟨fun y z => (hz y).trans (hz z).symm⟩⟩

theorem finite_etale_local (x : S) [IsLocalization.Away x T] [IsNoetherianRing T]
    [IsLocalization.Away (algebraMap S A x) B] {m n : ℕ}
    (hm : x^m ∈ projectiveIdeal S A) (hn : x^n ∈ unramifiedIdeal S A) :
    Module.Finite T B ∧ Algebra.Etale T B := by
  have hu (i : ℕ) : IsUnit (algebraMap S T (x^i)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit x).pow i
  obtain ⟨hf,hp⟩ := finite_projective_of_unit (B := B) (hu m)
    (local_factor x (projective_mem.mp hm))
  refine ⟨hf, RingHom.etale_algebraMap.mp ?_⟩
  rw [RingHom.Etale.iff_flat_and_formallyUnramified,RingHom.flat_algebraMap_iff,
    RingHom.formallyUnramified_algebraMap,RingHom.finitePresentation_algebraMap]
  exact ⟨inferInstance,local_unramified x (hu n) hn,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end
end ConjectureE.GeometricCohomology.Lefschetz
