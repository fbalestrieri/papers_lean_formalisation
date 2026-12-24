import ConjectureE.SymmetricModels.MovementCharacters
import ConjectureE.Ultra.AgreementLift
import ConjectureE.Ultra.ClosedDivisibility
import ConjectureE.LocalApproximation.LocalDensity

/-! # Moving a local point to a dense open with fixed Chow class modulo n -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
namespace ConjectureE.GeometricModels.Movement
open Infinitesimal SheafLift ZeroCycle Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 980000
set_option maxRecDepth 3500

variable {X V : Scheme.{0}} {n : ℕ}

/-- Hold the first point of the diagonal fixed, and vary the second
through a smooth étale agreement neighbourhood containing the given lift. -/
theorem move_open {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    (p : X ⟶ space K) [IsProper p] [Smooth p] [IsIntegral X] (hn : 0 < n)
    (x : RationalPoint p) (f : V ⟶ X) [IsOpenImmersion f] [Nonempty V] :
    ∃ (y : RationalPoint p) (v : space K ⟶ V), v ≫ f = y.val ∧
      ModN.mkQ n (RationalPoint.cls p y) = ModN.mkQ n (RationalPoint.cls p x) := by
  obtain ⟨T,v,hv,ha,w,hw⟩ := CurveMap.Plane.etale_agreement p n hn K x.val
  let a := v ≫ pullback.fst p p
  let b := v ≫ pullback.snd p p
  have he : a ≫ p = b ≫ p := by
    unfold a b
    rw [Category.assoc,Category.assoc,pullback.condition]
  have hw' : w ≫ a = 𝟙 _ ≫ x.val := by
    unfold a
    rw [← Category.assoc,hw,pullback.lift_fst,Category.id_comp]
  let q := pullback.snd a x.val
  let i := pullback.fst a x.val
  let t := pullback.lift w (𝟙 _) hw'
  obtain ⟨A,u,hu,d,hd⟩ := Scheme.exists_Spec_apply_eq (t (IsLocalRing.closedPoint K))
  have hr : Set.range t ⊆ Set.range u := by
    rintro _ ⟨z,rfl⟩
    exact ⟨d,by rw [hd,Subsingleton.elim z (IsLocalRing.closedPoint K)]⟩
  let t' := IsOpenImmersion.lift u t hr
  obtain ⟨O,hO,hI,_⟩ := EtaleScheme.integral_neighbourhood (u ≫ q) t'
  let j := O.ι ≫ u
  let t₀ := IsOpenImmersion.lift O.ι t' hO
  have ht : t₀ ≫ j ≫ q = 𝟙 _ := by
    unfold j t₀ t'
    rw [← Category.assoc,← Category.assoc,IsOpenImmersion.lift_fac,IsOpenImmersion.lift_fac]
    exact pullback.lift_snd ..
  haveI : Flat (i ≫ b) := flat_other p v x.val
  let g := j ≫ i ≫ b
  haveI := flat_dominant g
  obtain ⟨z,y,hy⟩ := g.denseRange.exists_mem_open f.isOpenEmbedding.isOpen_range (Set.range_nonempty f)
  obtain ⟨d',_,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) y z hy
  haveI : Nonempty ↥(pullback f g) := ⟨d'⟩
  let l := pullback.fst f g
  let r := pullback.snd f g
  obtain ⟨z,hz⟩ := LocalApproximation.local_density (j ≫ q) t₀ ht r
  let z' := z ≫ r ≫ j ≫ i
  have hx : z' ≫ a = x.val := by
    have e : i ≫ a = q ≫ x.val := pullback.condition
    unfold z'
    simp only [Category.assoc,e]
    rw [← Category.assoc j q,← Category.assoc r,← Category.assoc z,hz,Category.id_comp]
  have hy : (z' ≫ b) ≫ p = 𝟙 _ := by
    rw [Category.assoc,← he,← Category.assoc,hx,x.property]
  let y' : RationalPoint p := ⟨z' ≫ b,hy⟩
  have hlink : Linked p n x.val y'.val := ⟨T,a,b,inferInstance,he,ha,z',hx,rfl⟩
  refine ⟨y',z ≫ l,?_,eq_mod hn (fun χ => linked_character _ _ _ hlink.symm χ)⟩
  change (z ≫ l) ≫ f = z' ≫ b
  have h : l ≫ f = r ≫ g := pullback.condition
  simp only [Category.assoc,h,g,z']

theorem move_at {k : Type} [Field k] [NumberField k] (v : Place k)
    (p : X ⟶ space v.FieldAt) [IsProper p] [Smooth p] [IsIntegral X] (hn : 0 < n)
    (x : RationalPoint p) (f : V ⟶ X) [IsOpenImmersion f] [Nonempty V] :
    ∃ (y : RationalPoint p) (b : space v.FieldAt ⟶ V), b ≫ f = y.val ∧
      ModN.mkQ n (RationalPoint.cls p y) = ModN.mkQ n (RationalPoint.cls p x) := by
  cases v with
  | finite w =>
    letI := FinitePlaces.nontriviallyNormed w
    exact move_open (K := FinitePlaces.Completion w) p hn x f
  | real w h => exact move_open (K := ℝ) p hn x f
  | complex w h => exact move_open (K := ℂ) p hn x f

end
end ConjectureE.GeometricModels.Movement
