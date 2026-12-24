import ConjectureE.GeometricCohomology.Restriction.RationalEquation

/-! # Roots of unity and local primitives of singular one-cocycles -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n d r : ℕ}

open Cartan CategoryTheory.Limits ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
  {i : Y ⟶ X} {F : MvPolynomial (Fin (n+1)) ℂ} {ι : Type}

variable (hj : j ≫ projectiveStructure ℂ n = p) {l t : Fin (n+1)} {k : ℕ}

open Weak Support Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial
variable {e : ℕ} [NeZero e] {ζ : ℂˣ} (h : IsPrimitiveRoot ζ e)

def phase (h : IsPrimitiveRoot ζ e) (x : ZMod e) : ℂ :=
  (h.zmodEquivZPowers x).toMul.val.val

omit [NeZero e] in
theorem phase_add (a b : ZMod e) : phase h (a + b) = phase h a * phase h b := by
  rw [phase,map_add]
  rfl

omit [NeZero e] in
theorem phase_zero : phase h 0 = 1 := by rw [phase,map_zero];rfl

omit [NeZero e] in
theorem phase_inj : Function.Injective (phase h) := by
  intro a b hab
  exact h.zmodEquivZPowers.injective (Additive.toMul.injective (Subtype.ext (Units.ext hab)))

theorem phase_pow (a : ZMod e) : phase h a ^ e = 1 := by
  let z := (h.zmodEquivZPowers a).toMul
  have hz : z.val ∈ rootsOfUnity e ℂ := h.zpowers_eq ▸ z.2
  exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val
    (show z.val ^ e = 1 from hz))

theorem phase_onto (c : ℂ) (hc : c ^ e = 1) : ∃ a : ZMod e, phase h a = c := by
  have hu : IsUnit c := (isUnit_pow_iff (NeZero.ne e)).mp (by rw [hc];exact isUnit_one)
  have hc' : hu.unit ∈ Subgroup.zpowers ζ := by
    rw [h.zpowers_eq]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val,hu.unit_spec,hc];rfl)
  let a := Additive.ofMul (⟨hu.unit,hc'⟩ : Subgroup.zpowers ζ)
  exact ⟨h.zmodEquivZPowers.symm a,by rw [phase,AddEquiv.apply_symm_apply];exact hu.unit_spec⟩

section General

variable {T : TopCat.{0}} {K : Type} [CommRing K] {c : SC T K 1}
  {U V : Set T} {u v : T → K}

def Primitive (c : SC T K 1) (U : Set T) (u : T → K) : Prop :=
  Potential (cut (Support.sub U) K 1 c) (u ∘ (Support.sub U))

theorem Primitive.mono (h : Primitive c U u) (i : V ⊆ U) : Primitive c V u := by
  let f : space V ⟶ space U := TopCat.ofHom ⟨Set.inclusion i,continuous_inclusion i⟩
  have he := Potential.pull h f
  rw [← cut_comp] at he
  exact he

theorem primitive_near [StronglyLocallyContractibleSpace T] (hc : Node.Subdivision.deriv c = 0)
    (x : T) : ∃ (U : Set T) (u : T → K), IsOpen U ∧ x ∈ U ∧ Primitive c U u := by
  obtain ⟨V,⟨hv,hv'⟩,_⟩ := (StronglyLocallyContractibleSpace.contractible_basis x).mem_iff.mp
    (Filter.univ_mem : Set.univ ∈ 𝓝 x)
  obtain ⟨u,hu⟩ := potential (x := cut (Support.sub V) K 1 c)
    (by rw [← cut_deriv,hc,map_zero]) (contractible_zero (space V) _ 0)
  classical
  let w (y : T) := if h : y ∈ V then u ⟨y,h⟩ else 0
  have he : Primitive c V w := by
    have hh : w ∘ Support.sub V = u := funext fun y => dif_pos y.property
    unfold Primitive
    rwa [hh]
  exact ⟨interior V,w,isOpen_interior,mem_interior_iff_mem_nhds.mpr hv,he.mono interior_subset⟩

theorem Primitive.constant [StronglyLocallyContractibleSpace T]
    (h : Primitive c U u) (j : Primitive c V v) {x : T}
    (hu : U ∈ 𝓝 x) (hv : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, u y - v y = u x - v x := by
  obtain ⟨W,⟨hw,hc⟩,hs⟩ := (StronglyLocallyContractibleSpace.contractible_basis x).mem_iff.mp
    (inter_mem hu hv)
  have a := h.mono (show W ⊆ U from Set.Subset.trans hs Set.inter_subset_left)
  have b := j.mono (show W ⊆ V from Set.Subset.trans hs Set.inter_subset_right)
  filter_upwards [hw] with y hy
  exact Potential.diff a b ⟨y,hy⟩ ⟨x,mem_of_mem_nhds hw⟩

end General
end
end ConjectureE.GeometricCohomology.Lefschetz.Analytic
