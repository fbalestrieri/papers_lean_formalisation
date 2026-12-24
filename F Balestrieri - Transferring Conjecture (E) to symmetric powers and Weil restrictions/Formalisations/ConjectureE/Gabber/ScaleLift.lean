import ConjectureE.Gabber.ImageExponent

/-! # Lifting a map after multiplication by a section -/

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

variable {Q : Type} [AddCommGroup Q] [Module R Q]

theorem scale_lift (u : N →ₗ[R] P) (f : M →ₗ[R] P) (s : Q →ₗ[R] R)
    (h : ∀ x, f x ∈ LinearMap.range u)
    (k : ∀ (y : Q) (t : N), u t = 0 → s y • t = 0) :
    ∃ v : (M ⊗[R] Q) →ₗ[R] N, ∀ x y t, u t = f x → v (x ⊗ₜ[R] y) = s y • t := by
  choose g hg using fun x => (show ∃ t, u t = f x from h x)
  have he (x : M) (y : Q) (t : N) (ht : u t = f x) : s y • g x = s y • t := by
    have hz := k y (g x-t) (by rw [map_sub,hg,ht,sub_self])
    rwa [smul_sub,sub_eq_zero] at hz
  let v : M →ₗ[R] Q →ₗ[R] N :=
    { toFun := fun x => s.smulRight (g x)
      map_add' := by
        intro a b
        ext1 y
        change s y • g (a+b) = s y • g a + s y • g b
        rw [← smul_add]
        exact he _ _ _ (by rw [map_add,hg,hg,map_add])
      map_smul' := by
        intro r a
        ext1 y
        change s y • g (r • a) = r • s y • g a
        rw [smul_comm r]
        exact he _ _ _ (by rw [map_smul,hg,map_smul]) }
  exact ⟨TensorProduct.lift v,he⟩

end
end ConjectureE.Gabber
