import ConjectureE.Gabber.TwistedKernels

/-! # Coherence and local detection on affine probes -/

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

namespace Twisted
variable {F H J : Twisted z W r} {m : ℕ}

open OpenPair

/-- On the Noetherian schemes used below, finite generation on probes is
equivalent to coherence. -/
def Coherent (F : Twisted z W r) : Prop := ∀ a, Module.Finite a.R (F.obj a)

theorem Bundle.coherent (h : F.Bundle m) : F.Coherent := h.finite

theorem Coherent.restrict (h : F.Coherent) (i : V ≤ W) : (F.restrict i).Coherent :=
  fun a => h (a.grow i)

theorem Coherent.copies (h : F.Coherent) (d : ℕ) : (F.copies d).Coherent := by
  intro a
  haveI := h a
  exact inferInstanceAs (Module.Finite a.R (Fin d → F.obj a))

theorem Coherent.tensor {s : ℕ} {J₁ : Twisted z W s} (h : F.Coherent)
    (g : J₁.Coherent) : (F.tensor J₁).Coherent := by
  intro a
  haveI := h a
  haveI := g a
  exact inferInstanceAs (Module.Finite a.R (TensorProduct a.R (F.obj a) (J₁.obj a)))

theorem local_finite {M : Type} [AddCommGroup M] [Module R M]
    (t : Set R) (ht : Ideal.span t = ⊤)
    (N : ∀ x : t, ModObj (Left x.val))
    (u : ∀ x : t, M → N x)
    (hc : ∀ x : t, Cartesian (algebraMap R (Left x.val)) (u x))
    (hf : ∀ x : t, Module.Finite (Left x.val) (N x)) : Module.Finite R M := by
  letI : ∀ x : t, Module R (N x) :=
    fun x => Module.compHom (N x).obj (algebraMap R (Left x.val))
  haveI : ∀ x : t, IsScalarTower R (Left x.val) (N x) :=
    fun _ => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f : ∀ x : t, M →ₗ[R] N x := fun x => (hc x).lin.linear
  haveI : ∀ x : t, IsLocalizedModule.Away x.val (f x) := fun x => (hc x).localized x.val
  exact Module.Finite.of_localizationSpan' t ht (Rₚ := fun x => Left x.val) f hf

theorem coherent_of_local
    (h : ∀ t : X, t ∈ W → ∃ V : X.Opens, t ∈ V ∧
      ∀ a : Point z W, a.P.Inside V → Module.Finite a.R (F.obj a)) : F.Coherent := by
  intro a
  let t : Set a.R := {x | Module.Finite (Left x) (F.obj (a.away x))}
  have ht : Ideal.span t = ⊤ := by
    by_contra e
    obtain ⟨q,hq,hl⟩ := Ideal.exists_le_maximal _ e
    let x : PrimeSpectrum a.R := ⟨q,hq.isPrime⟩
    obtain ⟨U,hu,hf⟩ := h _ (a.inside x)
    obtain ⟨_,⟨y,rfl⟩,hy,he⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show x ∈ ((a.P.map ⁻¹ᵁ U).1 : Set (PrimeSpectrum a.R)) from hu) (a.P.map ⁻¹ᵁ U).isOpen
    apply hy
    apply hl
    apply Ideal.subset_span
    apply hf (a.away y)
    intro s
    apply he
    change PrimeSpectrum.comap (algebraMap a.R (Left y)) s ∈ (PrimeSpectrum.basicOpen y : Set _)
    rw [← PrimeSpectrum.localization_away_comap_range (Left y)]
    exact ⟨s,rfl⟩
  exact local_finite t ht (fun x => F.obj (a.away x.val))
    (fun x => F.map (Arrow.toAway a x.val)) (fun x => F.cart (Arrow.toAway a x.val))
    (fun x => x.property)

end Twisted

end Twist

end
end ConjectureE.Gabber
