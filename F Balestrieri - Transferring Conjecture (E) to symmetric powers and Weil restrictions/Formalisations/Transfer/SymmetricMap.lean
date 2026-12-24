import Transfer.SymmetricMapDescent

/-! # Morphisms to the symmetric quotient and their geometric fibres -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.Transfer.SymmetricMap
open ZeroCycle SheafLift Symmetric.Atlas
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

/-- A configuration over M contains every geometric sheet of the
degree-m family, each with multiplicity one. -/
def Presents [Algebra L M] (x : space M ⟶ Y) (hx : x ≫ s = toBase L M)
    (u : space M ⟶ Q) : Prop :=
  ∃ z : space M ⟶ P, z ≫ unordered p (Fin m) = u ∧
    Function.Injective (fun j => z ≫ entry p j) ∧
    ∀ j : Fin m, ∃ a : K →ₐ[L] M, z ≫ entry p j = D.value x hx a

variable [Nonempty (Fin m)] [Smooth s] [IsProper p]

/-- The descended morphism evaluates as the unordered tuple on every
geometric fibre with distinct images. -/
theorem morphism (hm : Module.finrank L K = m) :
    ∃ g : Y ⟶ Q, g ≫ quotientStructure p (i := i) G = s ≫ toBase k L ∧
      ∀ {Ω : Type} [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
        (x : space Ω ⟶ Y) (hx : x ≫ s = toBase L Ω) (u : space Ω ⟶ Q),
        D.Presents i x hx u → x ≫ g = u := by
  obtain ⟨B,_,_,_,⟨e⟩⟩ := finite_split hm
  obtain ⟨g,hg,hg'⟩ := D.descend i hm e
  refine ⟨g,hg,?_⟩
  intro Ω _ _ _ x hx u hu
  obtain ⟨z,hz,hz',h⟩ := hu
  let a : B →ₐ[L] Ω := IsAlgClosed.lift
  let y := pullback.lift x (Spec.map (CommRingCat.ofHom a.toRingHom)) (hx.trans (arrows a).symm)
  have hy : y ≫ ZeroCycle.projection B s = x := pullback.lift_fst ..
  have hby : (y ≫ ZeroCycle.projection B s) ≫ s = toBase L Ω := by rw [hy,hx]
  have ha : y ≫ structureMap B s = Spec.map (CommRingCat.ofHom a.toRingHom) :=
    pullback.lift_snd ..
  choose b hb using h
  have hb' : Function.Injective b := by
    intro l l' e'
    apply hz'
    exact (hb l).trans (by rw [e',← hb])
  let A := Equiv.ofBijective _ (post_bijective hm e a)
  let σ := Equiv.ofBijective (A.symm ∘ b)
    ((Finite.injective_iff_bijective).mp (A.symm.injective.comp hb'))
  rw [← hz,← hy,Category.assoc,hg',quotient,← Category.assoc,ordered_fibre]
  refine ⟨σ,fun j => ?_⟩
  rw [D.coordinate i e y hby a ha,hb]
  exact D.value_congr hy.symm (A.apply_symm_apply (b j)).symm

end Family

end
end ConjectureE.Transfer.SymmetricMap
