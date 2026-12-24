import ConjectureE.Gabber.GlobalTwistedSections

/-! # A finite family of sections generating a tensor power -/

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

variable (E : Twisted z ⊤ 1)

def tensorZero : Twisted z ⊤ 0 where
  obj := (E.power n).obj
  map := (E.power n).map
  cart := (E.power n).cart
  id := (E.power n).id
  comp := (E.power n).comp
  weight {_ b} f u x := by
    have he : (b.P.scalar u).val ^ (1*n) = 1 := by
      rw [one_mul,← Units.val_pow_eq_pow_val,Probe.scalar_pow,Units.val_one]
    rw [(E.power n).weight,he,pow_zero]

theorem tensorZero_bundle (h : E.Bundle m) : (tensorZero E).Bundle (m^n) :=
  ⟨(h.power n).finite,(h.power n).proj,(h.power n).rank⟩

/-- A global system of coordinates on the tensor power of a twisted bundle. -/
structure Coordinates where
  L : Twisted z ⊤ 0
  bundle : L.Bundle 1
  d : ℕ
  s : Fin (d+1) → L.Hom (tensorZero E)
  spans : ∀ t : X, ∃ U : X.Opens, t ∈ U ∧ ∀ (a : Point z ⊤), a.P.Inside U →
    ∀ e : a.R ≃ₗ[a.R] L.obj a,
      Submodule.span a.R (Set.range (fun i => (s i).app a (e 1))) = ⊤

def oneCopy (L : Twisted z ⊤ 0) (i : Fin m) : L.Hom (L.copies m) where
  app a := LinearMap.single (R := a.R) (φ := fun _ => (L.obj a).obj) i
  natural {a b} f x := by
    funext j
    change L.map f ((Pi.single i x : Fin m → L.obj a) j) = (Pi.single i (L.map f x) : Fin m → L.obj b) j
    by_cases h : j = i
    · subst j; rw [Pi.single_eq_same,Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,(L.cart f).lin.zero]

theorem oneCopy_span {L K : Twisted z ⊤ 0} (f : (L.copies m).Hom K) (a : Point z ⊤)
    (hf : Function.Bijective (f.app a)) (e : a.R ≃ₗ[a.R] L.obj a) :
    Submodule.span a.R (Set.range (fun i => (f.comp (oneCopy L i)).app a (e 1))) = ⊤ := by
  let g : (Fin m → a.R) ≃ₗ[a.R] (L.copies m).obj a := LinearEquiv.piCongrRight (fun _ => e)
  let b := (Pi.basisFun a.R (Fin m)).map (g.trans (LinearEquiv.ofBijective (f.app a) hf))
  suffices h : (fun i => (f.comp (oneCopy L i)).app a (e 1)) = ⇑b by
    rw [h]; exact b.span_eq
  funext i
  change f.app a (Pi.single i (e 1)) = f.app a (g (Pi.basisFun a.R _ i))
  rw [Pi.basisFun_apply]
  apply congrArg (f.app a)
  funext j
  change (Pi.single i (e 1) : Fin m → L.obj a) j = e ((Pi.single i 1 : Fin m → a.R) j)
  by_cases h : j = i
  · subst j; rw [Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

theorem coordinates {k : Type} [Field k] [Infinite k] [Nonempty X]
    (p : X ⟶ space k) (hp : ProjectiveOver p) (h : E.Bundle m) (hm : 0 < m) :
    Nonempty (Coordinates E) := by
  haveI := hp.proper _
  haveI := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨P⟩ := present p hp (tensorZero_bundle E h)
  let I := Fin (P.d+1) × Fin (m^n)
  have hi : Fintype.card I ≠ 0 := by
    simp only [I,Fintype.card_prod,Fintype.card_fin]
    positivity
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hi
  let e := Fintype.equivFinOfCardEq hd
  let s (t : I) := (P.g t.1).comp (oneCopy P.L t.2)
  refine ⟨⟨P.L,P.bundle,d,s ∘ e.symm,fun t => ?_⟩⟩
  obtain ⟨U,ht,i,hi⟩ := P.covers t
  refine ⟨U,ht,fun a ha u => top_unique ?_⟩
  rw [← oneCopy_span (P.g i) a (hi a ha) u]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨e (i,j),by simp only [Function.comp_apply,Equiv.symm_apply_apply]; rfl⟩

end Twist

end
end ConjectureE.Gabber
