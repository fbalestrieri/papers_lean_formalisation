import Transfer.SymmetricMap
import Transfer.BirationalAction

/-! # The rational graph leading to the smooth marked model -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer.SymmetricMap
open GeometricModels ZeroCycle SheafLift Symmetric.Atlas
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k L K F M : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Field K]
    [Field F] [Field M] [Algebra L K] [Module.Finite L K] [Algebra L F]
    {m : ℕ} {X Y S T : Scheme.{0}}

variable [Algebra k L] {p : X ⟶ space k} {s : Y ⟶ space L} {σ : Type}

namespace Family
variable (D : Family p s K)
variable (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion i]
local notation "ε" => (∅ : Set (Equiv.Perm (Fin m)))
local notation "G" => (Set.univ : Set (Equiv.Perm (Fin m)))
local notation "P" => globalQuotient p (i := i) ε
local notation "Q" => globalQuotient p (i := i) G
local notation "π" => ZeroCycle.projection F s
local notation "r" => structureMap F s

local notation "W" => globalConfiguration p (i := i) (Fin m)

/-- The unordered tuple agrees with a given configuration after extension
to an algebraically closed field. -/
def Displays [Algebra L M] (x : RationalPoint (structureMap M s)) (u : space M ⟶ (W).toScheme) :
    Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra L Ω) (_ : IsAlgClosed Ω) (a : M →ₐ[L] Ω)
    (h : (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ x.val ≫ ZeroCycle.projection M s) ≫ s =
      toBase L Ω),
    D.Presents i _ h (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ u ≫ (W).ι)

variable [Nonempty (Fin m)] [IsProper s] [IsProper p]

omit [IsProper s] in
theorem quotient_map (hs : Variety s) (hm : Module.finrank L K = m) :
    ∃ g : Y ⟶ Q, g ≫ quotientStructure p (i := i) G = s ≫ toBase k L ∧
      ∀ {A : Type} [Field A] [Algebra L A] (x : RationalPoint (structureMap A s))
        (u : space A ⟶ (W).toScheme), D.Displays i x u →
        (x.val ≫ ZeroCycle.projection A s) ≫ g = u ≫ (W).ι := by
  haveI := hs.smooth
  obtain ⟨g,hg,h⟩ := D.morphism i hm
  refine ⟨g,hg,?_⟩
  intro A _ _ x u hu
  obtain ⟨Ω,_,_,_,a,he,ha⟩ := hu
  letI : Algebra A Ω := a.toRingHom.toAlgebra
  haveI : Surjective (toBase A Ω) := ⟨Function.surjective_to_subsingleton _⟩
  haveI : Flat (toBase A Ω) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  rw [← cancel_epi (toBase A Ω),← Category.assoc]
  exact h _ he _ ha

variable {i} {l : Fin m}

/-- Form the graph over L by pulling back the configuration open and
evaluating there in the smooth model. The given local tuple witnesses
nonemptiness of the domain. -/
theorem graph (hs : Variety s) (hm : Module.finrank L K = m) (R : MarkedResolution p i l)
    [Algebra L M] (x₀ : RationalPoint (structureMap M s)) (u₀ : space M ⟶ (W).toScheme)
    (h₀ : D.Displays i x₀ u₀) :
    ∃ Φ : CH0 s →+ CH0 (structureMap L R.s),
      (∀ z, CH0.degree _ (Φ z) = CH0.degree _ z) ∧
      ∀ {A : Type} [Field A] [CharZero A] [Algebra L A]
        (x : RationalPoint (structureMap A s))
        (y : RationalPoint (structureMap A (structureMap L R.s)))
        (u : space A ⟶ (W).toScheme),
        D.Displays i x u →
        y.val ≫ ZeroCycle.projection A (structureMap L R.s) ≫ ZeroCycle.projection L R.s = u ≫ R.o →
        ∀ {n : ℕ} (z : CH0 s), ModN.mkQ n (CH0.scalarExtension A s z) =
          ModN.mkQ n (RationalPoint.cls _ x) →
          ModN.mkQ n (CH0.scalarExtension A _ (Φ z)) = ModN.mkQ n (RationalPoint.cls _ y) := by
  obtain ⟨g,hg,h⟩ := D.quotient_map i hs hm
  let U := pullback g (W).ι
  let j := pullback.fst g (W).ι
  let a := pullback.snd g (W).ι
  let v := pullback.lift _ _ (h x₀ u₀ h₀)
  haveI : Nonempty ↥U := ⟨v (IsLocalRing.closedPoint M)⟩
  have he : (a ≫ R.o) ≫ R.s = (j ≫ s) ≫ toBase k L := by
    rw [Category.assoc,R.ho,configurationStructure,← Category.assoc,
      ← show j ≫ g = a ≫ (W).ι from pullback.condition,Category.assoc,hg,Category.assoc]
  let t := pullback.lift _ _ he
  have ht : t ≫ structureMap L R.s = j ≫ s := pullback.lift_snd ..
  obtain ⟨B,hB⟩ := Birational.graph hs
    (ProjectiveSpace.variety_extension R.s R.variety (toBase k L)).projective j t ht
  refine ⟨B.action,B.degree,?_⟩
  intro A _ _ _ x y u hx hy n z hz
  let w := pullback.lift _ _ (h x u hx)
  have hw : w ≫ j = x.val ≫ ZeroCycle.projection A s := pullback.lift_fst ..
  have hw' : w ≫ a = u := pullback.lift_snd ..
  apply Birational.Graph.congr hB x y w hw.symm _ z hz
  apply pullback.hom_ext
  · change _ ≫ ZeroCycle.projection L R.s = _ ≫ ZeroCycle.projection L R.s
    rw [Category.assoc,hy,Category.assoc,
      show t ≫ ZeroCycle.projection L R.s = a ≫ R.o from pullback.lift_fst ..,
      ← Category.assoc,hw']
  change _ ≫ structureMap L R.s = _ ≫ structureMap L R.s
  have hx' : (x.val ≫ ZeroCycle.projection A s) ≫ s = toBase L A := by
    rw [Category.assoc,ZeroCycle.projection,pullback.condition,← Category.assoc]
    exact (congrArg (· ≫ toBase L A) x.property).trans (Category.id_comp _)
  rw [Category.assoc w,ht,← Category.assoc w,hw,hx',Category.assoc,
    ZeroCycle.projection,pullback.condition,← Category.assoc]
  exact (congrArg (· ≫ toBase L A) y.property).trans (Category.id_comp _)

end Family

end
end ConjectureE.Transfer.SymmetricMap
