import ConjectureE.Gabber.CartesianMaps

/-! # Composition and extension of cartesian module maps -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open TensorProduct
open scoped TensorProduct
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {M N P : Type} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
  [AddCommMonoid P] [Module T P] {σ : R →+* S} {τ : S →+* T}

namespace Cartesian
variable {f : M → N} {g : N → P}

theorem extend (hf : Cartesian σ f) {i : M → P} (hi : LinearOver (τ.comp σ) i) :
    ∃! u : N → P, LinearOver τ u ∧ ∀ m, u (f m) = i m := by
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI := τ.toAlgebra
  letI := (τ.comp σ).toAlgebra
  letI := Module.compHom P τ
  letI := Module.compHom P (τ.comp σ)
  haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' (R := R) (S := S) (A := T) rfl
  haveI : IsScalarTower S T P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower R T P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower R S P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let u := hf.base.lift hi.linear
  have h : LinearOver τ u := ⟨map_add u,fun s n => u.map_smul s n⟩
  have he (m : M) : u (f m) = i m := hf.base.lift_eq _ m
  exact ⟨u,⟨h,he⟩,fun v hv => hf.determine hv.1 h (fun m => (hv.2 m).trans (he m).symm)⟩

end Cartesian

theorem Cartesian.of_extend {f : M → N} (h : LinearOver σ f)
    (H : ∀ (Q : Type) [AddCommMonoid Q] [Module S Q] (u : M → Q), LinearOver σ u →
      ∃! v : N →ₗ[S] Q, ∀ m, v (f m) = u m) : Cartesian σ f := by
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine ⟨h,IsBaseChange.of_lift_unique _ ?_⟩
  intro Q _ _ _ _ u
  obtain ⟨v,hv,he⟩ := H Q u (LinearOver.over (S := S) u)
  exact ⟨v,LinearMap.ext hv,fun w hw => he w (LinearMap.congr_fun hw)⟩

theorem Cartesian.extend_linear {f : M → N} (h : Cartesian σ f)
    {Q : Type} [AddCommMonoid Q] [Module S Q] {u : M → Q} (hu : LinearOver σ u) :
    ∃! v : N →ₗ[S] Q, ∀ m, v (f m) = u m := by
  obtain ⟨v,⟨hv,he⟩,hv'⟩ := h.extend (τ := RingHom.id S) hu
  let w : N →ₗ[S] Q := { toFun := v, map_add' := hv.add, map_smul' := hv.smul }
  refine ⟨w,he,?_⟩
  intro z hz
  exact LinearMap.ext (congrFun (hv' z ⟨⟨map_add z,fun r x => z.map_smul r x⟩,hz⟩))

namespace Cartesian
variable {f : M → N} {g : N → P}

theorem comp (hg : Cartesian τ g) (hf : Cartesian σ f) : Cartesian (τ.comp σ) (g ∘ f) := by
  apply of_extend (hg.lin.comp hf.lin)
  intro Q _ _ u hu
  obtain ⟨v,⟨hv,he⟩,_⟩ := hf.extend hu
  obtain ⟨w,hw,hw'⟩ := hg.extend_linear hv
  refine ⟨w,fun m => (hw _).trans (he m),?_⟩
  intro t ht
  apply hw'
  have hl : LinearOver τ (t ∘ g) :=
    ⟨fun a b => by simp [hg.lin.add],fun s n => by simp [hg.lin.smul]⟩
  exact congrFun (hf.determine hl hv (fun m => (ht m).trans (he m).symm))

theorem of_comp (hf : Cartesian σ f) (hg : LinearOver τ g)
    (h : Cartesian (τ.comp σ) (g ∘ f)) : Cartesian τ g := by
  apply of_extend hg
  intro Q _ _ u hu
  obtain ⟨w,hw,hw'⟩ := h.extend_linear (hu.comp hf.lin)
  have hl : LinearOver τ (w ∘ g) :=
    ⟨fun a b => by simp [hg.add],fun s n => by simp [hg.smul]⟩
  exact ⟨w,congrFun (hf.determine hl hu hw),fun t ht => hw' t (fun m => ht (f m))⟩

end Cartesian

end
end ConjectureE.Gabber
