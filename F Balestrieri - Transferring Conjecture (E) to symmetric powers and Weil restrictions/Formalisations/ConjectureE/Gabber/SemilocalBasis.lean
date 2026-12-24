import ConjectureE.Gabber.SemilocalSelection
import ConjectureE.Gabber.CartesianBases
import ConjectureE.Gabber.AwayCartesian

/-! # Spreading a finite basis from a semilocalisation -/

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
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [AddCommGroup P] {d r m n : ℕ}

namespace Selected
variable {T : Set (PrimeSpectrum R)}

theorem basis_semilocal [Finite (MaximalSpectrum R)] [Module.Finite R M] [Flat R M]
    (h : ∀ p : PrimeSpectrum R, rankAtStalk M p = m) : Nonempty (Basis (Fin m) R M) := by
  refine nonempty_basis_of_flat_of_finrank_eq R M m fun P => ?_
  letI : Field (R ⧸ P.asIdeal) := Ideal.Quotient.field _
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum (R ⧸ P.asIdeal)))
  have he := (rankAtStalk_baseChange (M := M) q).trans (h _)
  rw [rankAtStalk_eq_finrank_of_free] at he
  exact he

theorem factor {A : Type} [CommRing A] [Module A N] [Module S P]
    {j : R →+* A} {i : R →+* S} {k : A →+* S} (e : k.comp j = i)
    {u : M → N} {v : M → P} (hu : Cartesian j u) (hv : Cartesian i v) :
    ∃ g : N → P, Cartesian k g ∧ ∀ x, g (u x) = v x := by
  subst i
  obtain ⟨g,⟨hg,he⟩,_⟩ := hu.extend hv.lin
  exact ⟨g,hu.of_comp hg ((show g ∘ u = v from funext he).symm ▸ hv),he⟩

theorem spread [Module.FinitePresentation R M] (ht : T.Finite) {y : R} (hy : y ∈ away T)
    [Module (Localization.Away y) N] [Module.Finite (Localization.Away y) N]
    [Projective (Localization.Away y) N] {u : M → N}
    (hu : Cartesian (algebraMap R (Localization.Away y)) u)
    (hr : ∀ p : PrimeSpectrum (Localization.Away y), rankAtStalk N p = m) :
    ∃ x ∈ away T, Nonempty (Basis (Fin m) (Localization.Away x) (LocalizedModule.Away x M)) := by
  let S := Localization (away T)
  let A := Localization.Away y
  let P := LocalizedModule (away T) M
  let v := LocalizedModule.mkLinearMap (away T) M
  haveI : Finite (MaximalSpectrum S) := semilocal ht S
  have hi : IsUnit (algebraMap R S y) := IsLocalization.map_units S (⟨y,hy⟩ : away T)
  let f : A →+* S := IsLocalization.Away.lift y (g := algebraMap R S) hi
  have he : f.comp (algebraMap R A) = algebraMap R S := RingHom.ext fun t =>
    IsLocalization.Away.lift_eq (S := A) (g := algebraMap R S) y hi t
  have hv := Cartesian.of_base (IsLocalizedModule.isBaseChange (away T) S v)
  obtain ⟨g,hg,_⟩ := factor he hu hv
  letI := f.toAlgebra
  haveI : Module.Finite S P := Module.Finite.equiv hg.equiv
  haveI : Projective S P := Projective.of_equiv hg.equiv
  obtain ⟨b⟩ := basis_semilocal (R := S) (M := P) (m := m)
    (fun p => (hg.rank p).trans (hr _))
  obtain ⟨x,hx,b',_⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    (away T) v S b
  exact ⟨x,hx,⟨b'⟩⟩

theorem elements {x : R} (b : Basis (Fin m) (Localization.Away x) (LocalizedModule.Away x M)) :
    ∃ w : Fin m → M, ∀ {A E : Type} [CommRing A] [AddCommGroup E] [Module A E]
      {σ : R →+* A} {g : M → E}, Cartesian σ g → IsUnit (σ x) →
        ∃ v : Basis (Fin m) A E, ∀ i, v i = g (w i) := by
  let L := Localization.Away x
  let u := LocalizedModule.mkLinearMap (Submonoid.powers x) M
  have hu := Cartesian.of_base (IsLocalizedModule.isBaseChange (Submonoid.powers x) L u)
  choose t w hw using fun i => Cartesian.clear x hu (b i)
  have he : IsUnit (algebraMap R L x) := IsLocalization.Away.algebraMap_isUnit x
  let b' := b.unitsSMul (fun i => (he.unit)^(t i))
  have hb (i : Fin m) : b' i = u (w i) := by
    rw [show b' = b.unitsSMul _ from rfl,Basis.unitsSMul_apply,Units.smul_def,
      Units.val_pow_eq_pow_val,IsUnit.unit_spec]
    exact hw i
  refine ⟨w,?_⟩
  intro A E _ _ _ σ g hg hx
  let f := IsLocalization.Away.lift (S := L) x hx
  have hf : f.comp (algebraMap R L) = σ := RingHom.ext fun r =>
    IsLocalization.Away.lift_eq x hx r
  obtain ⟨v,hv,he'⟩ := factor hf hu hg
  exact ⟨hv.basis b',fun i => by rw [Cartesian.basis_apply,hb,he']⟩

end Selected

end
end ConjectureE.Gabber
