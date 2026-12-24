import ConjectureE.Gabber.UniformDenominators
import ConjectureE.Gabber.ProjectiveTwistedBundle

/-! # Generation by finitely many twists of an ordinary line -/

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

namespace Twisted
variable {K : Twisted z ⊤ 0}

/-- A list of global maps. At every point one of its blocks forms a basis
after trivializing the common line. -/
structure Presentation (K : Twisted z ⊤ 0) (m : ℕ) where
  L : Twisted z ⊤ 0
  bundle : L.Bundle 1
  d : ℕ
  g : Fin (d+1) → (L.copies m).Hom K
  covers : ∀ t : X, ∃ V : X.Opens, t ∈ V ∧ ∃ i, (g i).BijectiveOn V

variable {k : Type} [Field k] (p : X ⟶ space k) [LocallyOfFiniteType p]

include p in
theorem local_basis (hk : K.Bundle m) (t : X) (hw : IsAffineOpen W) (ht : t ∈ W) :
    ∃ (V : X.Opens) (f : (standard z W m).Hom (K.restrict le_top)),
      t ∈ V ∧ V ≤ W ∧ ∀ a : Point z W, a.P.Inside V → Function.Bijective (f.app a) := by
  let U := Window.ofAffine hw
  haveI : IsNoetherianRing U.R := U.P.noetherian p
  let H := K.restrict (le_top : W ≤ ⊤)
  obtain ⟨V,f,hV,hv,hf⟩ := local_map (F := scalars z W) (K := H) (H := H) U
    H.unitLeft (hk.restrict le_top).coherent (le_refl W)
      ((hk.restrict le_top).restrict le_rfl) (dvd_zero _) (Set.finite_singleton t)
      (Set.singleton_subset_iff.mpr ht)
  exact ⟨V,f,hV rfl,hv,hf⟩

open AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra

variable [CompactSpace X] [IsSeparated p] [Infinite k] {l : ℕ}
    (j : X ⟶ Proj (projGrading k l)) [IsClosedImmersion j]

include p in
theorem extend_near (hk : K.Bundle m) (t : X) :
    ∃ (V : X.Opens) (b : ℕ), t ∈ V ∧ ∀ d ≥ b,
      ∃ g : (((ProjLine.line j z).doubleLine d).copies m).Hom K, g.BijectiveOn V := by
  obtain ⟨u,hU,hT⟩ := SymmetricPowerCharts.exists_common_affine j (𝟙 X) (fun _ : Unit => t)
  obtain ⟨V,f,hv,hi,hf⟩ := local_basis p hk t hU (hT ())
  obtain ⟨b,hb⟩ := (ProjLine.scale j z u).extend_basis p (ProjLine.cuts j z u)
    hU hk.coherent f hi hf
  exact ⟨V,b,hv,hb⟩

include p in
theorem present [Nonempty X] (hp : ProjectiveOver p) (hk : K.Bundle m) :
    Nonempty (Presentation K m) := by
  classical
  obtain ⟨l,j,hj,_⟩ := hp
  choose V b hv hg using extend_near p j hk
  have hc : Set.univ ⊆ ⋃ t, (V t : Set X) := fun t _ => Set.mem_iUnion.mpr ⟨t,hv t⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover _ (fun t => (V t).isOpen) hc
  let d := T.sup b
  choose g h using fun t : T => hg t.val d (Finset.le_sup t.property)
  have he (x : X) : ∃ t : T, x ∈ V t := by
    obtain ⟨t,ht,hx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    exact ⟨⟨t,ht⟩,hx⟩
  haveI : Nonempty T := (he (Classical.arbitrary X)).nonempty
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := T))
  let e := Fintype.equivFinOfCardEq ha
  refine ⟨⟨_,double_bundle (ProjLine.line_bundle j z) d,a,g ∘ e.symm,fun x => ?_⟩⟩
  obtain ⟨t,ht⟩ := he x
  exact ⟨V t,ht,e t,by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h t⟩

end Twisted

end Twist

end
end ConjectureE.Gabber
