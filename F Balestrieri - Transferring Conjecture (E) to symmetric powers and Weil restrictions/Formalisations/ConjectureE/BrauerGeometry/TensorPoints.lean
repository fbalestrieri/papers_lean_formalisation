import ConjectureE.BrauerGeometry.TensorFrames
import ConjectureE.Hensel.HenselPoints

/-! # Common twisted frames above algebraically closed fields -/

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

variable {K : Type} [Field K]

theorem lift_etale [IsAlgClosed K] (σ : R →+* K) (S : Type) [CommRing S] [Algebra R S]
    [Algebra.Etale R S] [Module.FaithfullyFlat R S] :
    ∃ τ : S →+* K, τ.comp (algebraMap R S) = σ := by
  haveI := etale_spec R S
  haveI : Surjective (spec (algebraMap R S)) :=
    ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := S)⟩
  obtain ⟨w,hw⟩ := Hensel.geometric_lift (spec (algebraMap R S)) (spec σ)
  refine ⟨(Spec.preimage w).hom,Param.spec_inj ?_⟩
  rw [← spec_comp,show spec (Spec.preimage w).hom = w from Spec.map_preimage _,hw]

/-- Lift two points over the same base to a single twisted probe.
The arrows include primitives relating the two initial choices. -/
theorem common_point [IsAlgClosed K] (σ : a.R →+* K) (τ : b.R →+* K)
    (h : spec σ ≫ a.P.map = spec τ ≫ b.P.map) :
    ∃ (c : Point z ⊤) (f : Arrow a c) (g : Arrow b c) (ρ : c.R →+* K),
      ρ.comp f.hom = σ ∧ ρ.comp g.hom = τ := by
  let V := pullback a.P.map b.P.map
  let i := pullback.fst a.P.map b.P.map
  let j := pullback.snd a.P.map b.P.map
  let x := pullback.lift (spec σ) (spec τ) h
  obtain ⟨l,u,hu⟩ := Param.local_lift x V.affineCover
  let p := V.affineCover.f l
  let U : Probe X := ⟨_,p ≫ i ≫ a.P.map⟩
  let r := (Spec.preimage (p ≫ i)).hom
  let s := (Spec.preimage (p ≫ j)).hom
  have hr : spec r = p ≫ i := Spec.map_preimage _
  have hs : spec s = p ≫ j := Spec.map_preimage _
  let f : a.P.Map U := ⟨r,by rw [hr,Category.assoc]⟩
  let g : b.P.Map U := ⟨s,by
    rw [hs,Category.assoc]
    exact congrArg (p ≫ ·) (pullback.condition (f := a.P.map) (g := b.P.map)).symm⟩
  let v := (Spec.preimage u).hom
  have hv : spec v = u := Spec.map_preimage _
  let a' := a.along f
  obtain ⟨S,_,_,_,_,F,hF⟩ := Arrow.local_arrow b a' g
  obtain ⟨ρ,hρ⟩ := lift_etale (R := a'.R) v S
  refine ⟨a'.refine S,(Arrow.along a f).trans (Arrow.inc a' S),F,ρ,?_,?_⟩
  · change ρ.comp ((algebraMap a'.R S).comp r) = σ
    rw [← RingHom.comp_assoc,hρ]
    apply Param.spec_inj
    rw [← spec_comp,hv,hr,← Category.assoc,hu]
    exact pullback.lift_fst ..
  · change ρ.comp F.base.hom = τ
    rw [hF]
    change ρ.comp ((algebraMap a'.R S).comp s) = τ
    rw [← RingHom.comp_assoc,hρ]
    apply Param.spec_inj
    rw [← spec_comp,hv,hs,← Category.assoc,hu]
    exact pullback.lift_snd ..

end Veronese
end Twist
end
end ConjectureE.Gabber
