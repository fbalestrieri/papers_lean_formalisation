import ConjectureE.GeometricCohomology.Jets.FrameChart

/-! # First-order detection of tangent vectors on an étale chart -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

variable [Algebra ℂ A] [Algebra ℂ B] {t : Fin m → B} {e : B →ₐ[ℂ] ℂ}
  (C : CoordinateChart t e)

local notation "z₀" => Jet.Analytification.coordinates t e

def tangent (v : Fin m → ℂ) : B →+* TrivSqZeroExt ℂ ℂ where
  toFun := fun a => (C.map z₀ a,fderiv ℂ (fun z => C.map z a) z₀ v)
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp
  map_add' := by
    intro a b
    apply TrivSqZeroExt.ext <;>
      simp [fderiv_fun_add (C.value a).differentiableAt (C.value b).differentiableAt]
  map_mul' := by
    intro a b
    apply TrivSqZeroExt.ext <;>
      simp [fderiv_fun_mul (C.value a).differentiableAt (C.value b).differentiableAt]
    ring

theorem tangent_const (v : Fin m → ℂ) (c : ℂ) :
    tangent C v (algebraMap ℂ B c) = TrivSqZeroExt.inl c := by
  apply TrivSqZeroExt.ext
  · exact (C.map z₀).commutes c
  change fderiv ℂ (fun z => C.map z (algebraMap ℂ B c)) z₀ v = 0
  simp

theorem tangent_coord (v : Fin m → ℂ) (j : Fin m) :
    (tangent C v (t j)).snd = v j := by
  let P : (Fin m → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have H : HasFDerivAt (fun z => C.map z (t j)) P z₀ :=
    P.hasFDerivAt.congr_of_eventuallyEq (C.section_eq.mono fun z hz => congrFun hz j)
  exact DFunLike.congr_fun H.fderiv v

variable (f : A →ₐ[ℂ] B) [IsOpenImmersion (sp f.toRingHom)] {s : Fin n → A}

theorem tangent_detect (hs : Function.Surjective (MvPolynomial.aeval (R := ℂ) s))
    {v w : Fin m → ℂ}
    (h : ∀ i, (tangent C v (f (s i))).snd = (tangent C w (f (s i))).snd) :
    v = w := by
  let ψ (v : Fin m → ℂ) := (tangent C v).comp f.toRingHom
  have he : (ψ v).comp (MvPolynomial.aeval (R := ℂ) s).toRingHom =
      (ψ w).comp (MvPolynomial.aeval (R := ℂ) s).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change tangent C v (f (MvPolynomial.aeval (R := ℂ) s _)) =
        tangent C w (f (MvPolynomial.aeval (R := ℂ) s _))
      rw [MvPolynomial.aeval_C,f.commutes,tangent_const,tangent_const]
    intro i
    change tangent C v (f (MvPolynomial.aeval (R := ℂ) s _)) =
      tangent C w (f (MvPolynomial.aeval (R := ℂ) s _))
    rw [MvPolynomial.aeval_X]
    exact TrivSqZeroExt.ext rfl (h i)
  have he' : ψ v = ψ w := by
    apply RingHom.ext
    intro a
    obtain ⟨P,rfl⟩ := hs a
    exact DFunLike.congr_fun he P
  have he'' : tangent C v = tangent C w := by
    apply sp_inj
    apply (cancel_mono (sp f.toRingHom)).mp
    rw [sp_comp,sp_comp]
    exact congrArg sp he'
  funext j
  rw [← tangent_coord C v,← tangent_coord C w,he'']

end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
