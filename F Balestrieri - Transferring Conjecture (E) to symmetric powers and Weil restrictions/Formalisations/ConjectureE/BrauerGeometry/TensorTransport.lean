import ConjectureE.BrauerGeometry.TensorFrames

/-! # Transport of tensor coordinates on overlaps -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

open scoped TensorProduct
open Twisted
variable {F H J : Twisted z ⊤ r} {m : ℕ}

open OpenPair
namespace Veronese

variable {E : Twisted z ⊤ 1} {a b : Point z ⊤}

variable {σ : a.R →+* S} {τ : b.R →+* S}

theorem generator_ratio (u v : Module.Basis (Fin 1) a.R (F.obj a)) :
    ∃ r : a.Rˣ, v 0 = r.val • u 0 := by
  let r := (lineEquiv u).symm (v 0)
  let s := (lineEquiv v).symm (u 0)
  have he : v 0 = r • u 0 := by
    conv => rhs; rw [← lineEquiv_one u, ← map_smul, smul_eq_mul, mul_one]
    exact ((lineEquiv u).apply_symm_apply _).symm
  have hf : u 0 = s • v 0 := by
    conv => rhs; rw [← lineEquiv_one v, ← map_smul, smul_eq_mul, mul_one]
    exact ((lineEquiv v).apply_symm_apply _).symm
  have hs : s * r = 1 := by
    apply (lineEquiv u).injective
    rw [← smul_eq_mul, map_smul, show lineEquiv u r = v 0 from (lineEquiv u).apply_symm_apply _,
      lineEquiv_one, hf]
  exact ⟨⟨r,s,(mul_comm _ _).trans hs,hs⟩,he⟩

theorem ratio_along (f : Arrow a b) (u : Module.Basis (Fin 1) a.R (F.obj a))
    (v : Module.Basis (Fin 1) b.R (F.obj b)) :
    ∃ r : b.Rˣ, v 0 = r.val • F.map f (u 0) := by
  simpa only [alongBasis_apply] using generator_ratio (alongBasis f u) v

def restrictForm (f : Arrow a b) (h : τ.comp f.hom = σ)
    (v : E.obj b →ₛₗ[τ] S) : E.obj a →ₛₗ[σ] S where
  toFun x := v (E.map f x)
  map_add' x y := by rw [(E.cart f).lin.add,map_add]
  map_smul' t x := by rw [(E.cart f).lin.smul,map_smulₛₗ,← h]; rfl

theorem extendForm (f : Arrow a b) (h : τ.comp f.hom = σ)
    (v : E.obj a →ₛₗ[σ] S) :
    ∃ w : E.obj b →ₛₗ[τ] S, ∀ x, w (E.map f x) = v x := by
  have hv : LinearOver (τ.comp f.hom) (⇑v) := by
    rw [h]; exact ⟨map_add _,fun t x => map_smulₛₗ _ _ _⟩
  obtain ⟨w,⟨hw,he⟩,_⟩ := (E.cart f).extend hv
  exact ⟨⟨⟨w,hw.add⟩,hw.smul⟩,he⟩

theorem restrictForm_injective (f : Arrow a b) (h : τ.comp f.hom = σ) :
    Function.Injective (restrictForm (E := E) f h) := by
  intro v w e
  have H : ⇑v = ⇑w := (E.cart f).determine (τ := τ)
    ⟨map_add _,fun t x => map_smulₛₗ _ _ _⟩ ⟨map_add _,fun t x => map_smulₛₗ _ _ _⟩
    (fun x => DFunLike.congr_fun e x)
  exact DFunLike.coe_injective H

theorem restrictForm_ne_zero (f : Arrow a b) (h : τ.comp f.hom = σ)
    {v : E.obj b →ₛₗ[τ] S} (hv : v ≠ 0) : restrictForm f h v ≠ 0 :=
  fun e => hv (restrictForm_injective f h (e.trans (show 0 = restrictForm f h (0 : E.obj b →ₛₗ[τ] S)
    from rfl)))

variable {D : Coordinates E}

theorem values_along (f : Arrow a b) (h : τ.comp f.hom = σ)
    (u : Module.Basis (Fin 1) a.R (D.L.obj a))
    (l : Module.Basis (Fin 1) b.R (D.L.obj b)) :
    ∃ r : Sˣ, ∀ (v : E.obj a →ₛₗ[σ] S) (w : E.obj b →ₛₗ[τ] S),
      (∀ y, w (E.map f y) = v y) →
        ∀ i, values D (l 0) w i = r.val * values D (u 0) v i := by
  obtain ⟨r,hr⟩ := ratio_along f u l
  refine ⟨Units.map τ.toMonoidHom r,fun v w he i => ?_⟩
  rw [hr,values_smul,values_nat D f _ v w h he]
  rfl

theorem form_scaled (e : Module.Basis (Fin (m+1)) a.R (E.obj a))
    (v w : E.obj a →ₛₗ[σ] S) (c : S) (h : ∀ i, v (e i) = c * w (e i)) :
    ∀ x, v x = c * w x := by
  have he : v = c • w := e.ext h
  exact fun x => DFunLike.congr_fun he x

/-- Proportionality of the displayed coordinates determines the original
linear functional up to a unit over any commutative test ring. Only the
first functional needs a normalized coordinate. -/
theorem Full.recover {x : D.L.obj a} (hx : Full D x) (hn : 0 < n)
    (e : Module.Basis (Fin (m+1)) a.R (E.obj a))
    {v w : E.obj a →ₛₗ[σ] S} {c : S}
    (h : ∀ i, values D x v i = c * values D x w i)
    {j : Fin (m+1)} (hv : v (e j) = 1) :
    ∃ r : Sˣ, ∀ y, w y = r.val * v y := by
  let d := c * w (e j) ^ (n-1)
  have he (i) : v (e i) = d * w (e i) := by
    apply (hx.family e hn).recover σ (v := fun i => w (e i))
      (w := fun i => v (e i)) (c := c) _ hv
    intro l
    rw [Param.Veronese.values,Param.Veronese.values,eval_forms,eval_forms,h]
  have hu : IsUnit d :=
    isUnit_of_mul_isUnit_left (show IsUnit (d * w (e j)) by rw [← he,hv]; exact isUnit_one)
  refine ⟨hu.unit⁻¹,fun y => ?_⟩
  rw [form_scaled e v w d he y]
  exact (hu.unit.inv_mul_cancel_left _).symm

end Veronese
end Twist
end
end ConjectureE.Gabber
