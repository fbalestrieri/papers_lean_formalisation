import ConjectureE.GeometricCohomology.Restriction.DerivationLift
import ConjectureE.GeometricCohomology.Restriction.GenericFactor

/-! # The projectivity obstruction is stable under derivations -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

variable {k S A : Type} [CommRing k] [CommRing S] [Algebra k S] [CommRing A] [Algebra S A]

/-- Stability under derivations over the constants. -/
def Stable (k : Type) [CommRing k] [Algebra k S] (J : Ideal S) : Prop :=
  ∀ δ : Derivation k S S, ∀ r ∈ J, δ r ∈ J

def projectiveIdeal (S A : Type) [CommRing S] [CommRing A] [Algebra S A] : Ideal S :=
  (splittingIdeal S A).comap (algebraMap S A)

theorem projective_mem {r : S} : r ∈ projectiveIdeal S A ↔ FactorsFree S A r := by
  constructor
  · rintro ⟨d,u,v,h⟩
    exact ⟨d,u,v,fun x => by rw [Algebra.smul_def]; exact h x⟩
  rintro ⟨d,u,v,h⟩
  exact ⟨d,u,v,fun x => by rw [← h,Algebra.smul_def r];rfl⟩

theorem projective_nonzero [IsDomain S] [Module.Finite S A] : projectiveIdeal S A ≠ ⊥ := by
  obtain ⟨r,hr,h⟩ := generic_factor (S := S) (M := A)
  intro he
  exact hr (Ideal.mem_bot.mp (he ▸ (projective_mem.mpr h)))

theorem stable_projective (h : ExtendsDerivations k (algebraMap S A)) :
    Stable k (projectiveIdeal S A) := by
  intro δ r hr
  obtain ⟨D,hD,hδ⟩ := h δ
  obtain ⟨d,u,v,hu⟩ := projective_mem.mp hr
  have hs (a : S) (x : A) : D (a • x) = a • D x + δ a • x := by
    rw [Algebra.smul_def,hD,hδ,mul_comm x,Algebra.smul_def,Algebra.smul_def]
  let w : Fin d → A →ₗ[S] S := fun i =>
    { toFun := fun x => δ (u i x) - u i (D x)
      map_add' := fun x y => by simp only [map_add]; abel
      map_smul' := fun a x => by
        simp only [map_smul,smul_eq_mul,δ.leibniz,hs,map_add,RingHom.id_apply]
        ring }
  apply projective_mem.mpr
  refine ⟨d+d,Fin.append w u,Fin.append v (fun i => D (v i)),fun x => ?_⟩
  have H := congrArg D (hu x)
  rw [hs,map_sum] at H
  simp only [hs,Finset.sum_add_distrib,hu] at H
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,w,LinearMap.coe_mk,AddHom.coe_mk,
    sub_smul,Finset.sum_sub_distrib]
  rw [eq_sub_of_add_eq' H]
  abel

end
end ConjectureE.GeometricCohomology.Lefschetz
