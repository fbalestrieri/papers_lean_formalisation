import ConjectureE.Gabber.FaithfulEqualizer

/-! # Base change for maps of modules over varying affine charts -/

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

/-- Semilinearity with an unbundled underlying function. -/
structure LinearOver (σ : R →+* S) (f : M → N) : Prop where
  add : ∀ a b, f (a + b) = f a + f b
  smul : ∀ r x, f (r • x) = σ r • f x

variable {f : M → N} {g : N → P}

namespace LinearOver

theorem zero (h : LinearOver σ f) : f 0 = 0 := by
  simpa using h.smul 0 0

def linear (h : LinearOver σ f) :
    letI := Module.compHom N σ
    M →ₗ[R] N := by
  letI := Module.compHom N σ
  exact { toFun := f, map_add' := h.add, map_smul' := h.smul }

theorem comp (hg : LinearOver τ g) (hf : LinearOver σ f) :
    LinearOver (τ.comp σ) (g ∘ f) where
  add x y := by simp [hf.add,hg.add]
  smul r x := by simp [hf.smul,hg.smul]

theorem over [Algebra R S] [Module R N] [IsScalarTower R S N] (f : M →ₗ[R] N) :
    LinearOver (algebraMap R S) f :=
  ⟨map_add _,fun r m => by rw [map_smul,IsScalarTower.algebraMap_smul]⟩

end LinearOver

def Cartesian (σ : R →+* S) (f : M → N) : Prop :=
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  letI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  ∃ h : LinearOver σ f, IsBaseChange S h.linear

namespace Cartesian

theorem lin (h : Cartesian σ f) : LinearOver σ f := h.choose

theorem base (h : Cartesian σ f) :
    letI := σ.toAlgebra
    letI := Module.compHom N σ
    letI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    IsBaseChange S h.lin.linear := h.choose_spec

theorem induction (h : Cartesian σ f) (z : N) (p : N → Prop)
    (zero : p 0) (image : ∀ m, p (f m)) (smul : ∀ (s : S) n, p n → p (s • n))
    (add : ∀ n n', p n → p n' → p (n + n')) : p z := by
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact h.base.inductionOn z p zero image smul add

theorem determine (h : Cartesian σ f) {g' : N → P} (hg : LinearOver τ g)
    (hg' : LinearOver τ g') (he : ∀ m, g (f m) = g' (f m)) : g = g' := by
  funext z
  exact h.induction z (fun a => g a = g' a) (hg.zero.trans hg'.zero.symm) he
    (fun s n hn => by dsimp only at *; rw [hg.smul,hg'.smul,hn])
    (fun n m hn hm => by dsimp only at *; rw [hg.add,hg'.add,hn,hm])

theorem compare [a : Algebra R S] [b : Module R N] [IsScalarTower R S N]
    (e : algebraMap R S = σ) (u : M →ₗ[R] N) :
    Cartesian σ u ↔ IsBaseChange S u := by
  have ha : a = σ.toAlgebra := Algebra.algebra_ext _ _ (DFunLike.congr_fun e)
  have hb : b = Module.compHom N σ :=
    Module.ext' _ _ (fun r x => (IsScalarTower.algebraMap_smul S r x).symm.trans
      (congrArg (· • x) (DFunLike.congr_fun e r)))
  subst a b
  letI := Module.compHom N σ
  constructor
  · intro h
    exact h.base
  · intro h
    exact ⟨⟨map_add u,fun r m => u.map_smul r m⟩,h⟩

theorem of_base [Algebra R S] [Module R N] [IsScalarTower R S N]
    {u : M →ₗ[R] N} (h : IsBaseChange S u) : Cartesian (algebraMap R S) u :=
  (compare rfl u).mpr h

theorem ring (σ : R →+* S) : Cartesian σ σ := by
  letI := σ.toAlgebra
  exact of_base (IsBaseChange.linearMap R S)

end Cartesian

end
end ConjectureE.Gabber
