import ConjectureE.GeometricCohomology.Restriction.PrimitivePhase

/-! # Coboundaries from pulled back roots of analytic sections -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision Lefschetz
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

open AlgebraicGeometry CategoryTheory.Limits ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification Lefschetz.Analytic

variable {X Y S T U V W : Scheme.{0}} {p : X ⟶ Spec CField}
    {q : Y ⟶ Spec CField} {m n : ℕ}

open Cartan Weak Support
variable {e : ℕ} [NeZero e] {ζ : ℂˣ} (h : IsPrimitiveRoot ζ e)

theorem coboundary_local {A : TopCat.{0}} {K : Type} [CommRing K]
    (x : cocycles (chains A) K 1) (u : A → K)
    (hu : ∀ z : A, ∃ V : Set A, IsOpen V ∧ z ∈ V ∧ Primitive x.val V u) :
    cls x = 0 := by
  have hz : ZeroOn (x.val - deriv (values u)) Set.univ := by
    intro z _
    obtain ⟨V,hV,hz,he⟩ := hu z
    have ho : IsOpenEmbedding (Support.sub V) :=
      ⟨emb _,by rwa [show Set.range (Support.sub V) = V from Subtype.range_val]⟩
    refine zero_range ho ?_ z ⟨⟨z,hz⟩,rfl⟩
    rw [map_sub,cut_deriv,cut_values,he,sub_self]
    exact ZeroOn.zero
  have hd : deriv (x.val - deriv (values u)) = 0 := by
    rw [Excision.deriv_sub,show deriv x.val = 0 from x.property,
      show deriv (deriv _) = 0 from Node.Cohomology.d_d (values u) _ _,sub_zero]
  obtain ⟨w,_,hw⟩ := germs_primitive hz hd
  exact (cls_zero x).mpr ⟨w + values u,(map_add _ _ _).trans
    ((congrArg (· + deriv (values u)) hw).trans (sub_add_cancel _ _))⟩

theorem primitive_pull {A B : TopCat.{0}} {K : Type} [CommRing K]
    {x : SC A K 1} {U : Set A} {u : A → K} (h : Primitive x U u)
    (f : B ⟶ A) {V : Set B} (hV : V ⊆ f ⁻¹' U) :
    Primitive (cut f K 1 x) V (u ∘ f) := by
  let g : space V ⟶ space U := TopCat.ofHom ⟨fun z => ⟨f z.val,hV z.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have he := Potential.pull h g
  rw [← cut_comp] at he
  unfold Analytic.Primitive
  rw [← cut_comp]
  exact he

def SplitAlong {A : TopCat.{0}} (L : Line (arcs p) (Pt p)) (e : ℕ) (f : A ⟶ points p) : Prop :=
  ∃ t : Pt p → A → ℂ, (∀ i x, f x ∈ L.U i → t i x ^ e = 1) ∧
    (∀ i x, f x ∈ L.U i → ∀ᶠ y in 𝓝 x, t i y = t i x) ∧
    ∀ i j x, f x ∈ L.U i → f x ∈ L.U j → t i x = L.g i j (f x) * t j x

theorem phase_line (p : X ⟶ Spec CField) [StronglyLocallyContractibleSpace (Pt p)]
    (a : Singular (points p) (ZMod e) 1) :
    ∃ L : Line (arcs p) (Pt p), Roots L e ∧
      ∀ {A : TopCat.{0}} (f : A ⟶ points p), SplitAlong L e f → restrict f (ZMod e) 1 a = 0 := by
  obtain ⟨x,rfl⟩ := (boundaries _ _ _).mkQ_surjective a
  let c : SC (points p) (ZMod e) 1 := x.val
  have hc : deriv c = 0 := x.property
  have h := (Complex.isPrimitiveRoot_exp e (NeZero.ne e)).isUnit_unit (NeZero.ne e)
  choose U u ho hx hu using primitive_near hc
  let L : Line (arcs p) (Pt p) := {
    U := U
    opened := ho
    covered x := ⟨x,hx x⟩
    g i j x := phase h (u i x - u j x)
    hol := by
      intro i j x h'
      refine (holAt_const (phase h (u i x - u j x))).congr ?_
      exact ((hu i).constant (hu j) ((ho _).mem_nhds h'.1) ((ho _).mem_nhds h'.2)).mono
        fun _ h' => congrArg (phase h) h'.symm
    self i x _ := by rw [sub_self,phase_zero]
    cocycle i j k x _ _ _ := by rw [← phase_add,sub_add_sub_cancel]
  }

  refine ⟨L,fun _ _ _ _ _ => phase_pow h _,?_⟩
  intro A f H
  obtain ⟨t,ht,ht',he⟩ := H
  have heq i j z (hi : f z ∈ U i) (hj : f z ∈ U j) :
      t i z = phase h (u i (f z) - u j (f z)) * t j z := he _ _ _ hi hj
  choose d hd using fun z => phase_onto h (t (f z) z) (ht _ _ (hx _))
  let v (z : A) := u (f z) (f z) - d z
  have hphase i z (hi : f z ∈ U i) : phase h (u i (f z) - v z) = t i z := by
    change phase h (_ - (_ - _)) = _
    rw [sub_sub_eq_add_sub,add_sub_right_comm,phase_add,hd,heq i (f z) z hi (hx _)]
  refine coboundary_local (cycleMap (Node.Cohomology.push f) (RingHom.id _) 1 x) v ?_
  intro z
  let i := f z
  have hz : f z ∈ U i := hx _
  obtain ⟨V,hV,oV,hz'⟩ := mem_nhds_iff.mp
    (inter_mem (((ho i).preimage f.hom.continuous).mem_nhds hz) (ht' _ _ hz))
  have ee : v ∘ Support.sub (X := A) V =
      (fun a : V => u i (f a.val) + -(u i (f z) - v z)) := by
    funext a
    have H := hV a.property
    have e := phase_inj h ((hphase i a.val H.1).trans (H.2.trans (hphase i z hz).symm))
    exact (eq_sub_iff_add_eq.mpr (by rw [← e]; exact add_sub_cancel (v a.val) _)).trans (sub_eq_add_neg ..)
  refine ⟨V,oV,hz',?_⟩
  unfold Analytic.Primitive
  rw [ee]
  exact Potential.shift (primitive_pull (hu i) f (hV.trans Set.inter_subset_left)) _

end
end ConjectureE.ComparisonTheory.Curve
