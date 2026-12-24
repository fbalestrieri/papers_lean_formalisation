import ConjectureE.SymmetricModels.Product
import ConjectureE.DivisionTheory.DivisionEtaleInvariant
import ConjectureE.DivisionTheory.DivisionEtaleSeparation

/-! # Invariant coordinates separate the finite permutation orbits -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open AffineSymmetricPower ProjectiveQuotient SymmetricPowerCharts
attribute [local instance] MvPolynomial.gradedAlgebra
namespace Atlas
variable {σ ι : Type} [Fintype ι] [DecidableEq ι] (p : X ⟶ space k)
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]

open DivisionTheory.Division Polynomial
variable [Algebra k A]
local notation "B₀" => ProductAlgebra k A ι
local notation "D₀" => invariantRing k A ι

theorem orbit_value (x y : B₀ →+* L)
    (h : x.comp (algebraMap D₀ B₀) = y.comp (algebraMap D₀ B₀)) (a : B₀) :
    ∃ g : Equiv.Perm ι, x (permute g a) = y a := by
  classical
  let s := Finset.univ.image (fun g : Equiv.Perm ι => permute g a)
  have hc (g : Equiv.Perm ι) (b : B₀) (hb : b ∈ s) : permute g b ∈ s := by
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨g*l,Finset.mem_univ _,DFunLike.congr_fun (permute_mul k A ι g l) a⟩
  let P := rootsPoly s
  have hp : P.map x = P.map y := by
    ext i
    rw [coeff_map,coeff_map]
    have hP : P.coeff i ∈ invariantRing k A ι :=
      fun g => rootsPoly_fixed (s := s) (MulSemiringAction.toRingEquiv (Equiv.Perm ι) B₀ g)
        (hc g) i
    exact DFunLike.congr_fun h ⟨_,hP⟩
  have hm : a ∈ s := Finset.mem_image.mpr
    ⟨1,Finset.mem_univ _,DFunLike.congr_fun (permute_one k A ι) a⟩
  have hz : (P.map x).eval (y a) = 0 := by
    rw [hp,eval_map_apply,show P.eval a = 0 from rootsPoly_zero hm,_root_.map_zero]
  dsimp only [P,rootsPoly] at hz
  rw [Polynomial.map_prod,eval_prod] at hz
  obtain ⟨b,hb,e⟩ := Finset.prod_eq_zero_iff.mp hz
  rw [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C] at e
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hb
  exact ⟨g,(sub_eq_zero.mp e).symm⟩

theorem orbit_map [CharZero L] (x y : B₀ →+* L)
    (h : x.comp (algebraMap D₀ B₀) = y.comp (algebraMap D₀ B₀)) :
    ∃ g : Equiv.Perm ι, ∀ b, x (permute g b) = y b := by
  classical
  by_contra! h'
  let r (g : Equiv.Perm ι) : B₀ →+ L :=
    (x.comp (permute g).toRingHom).toAddMonoidHom - y.toAddMonoidHom
  obtain ⟨b,hb⟩ := avoid_pair Finset.univ r 0 (fun g _ => by
    obtain ⟨a,ha⟩ := h' g
    exact ⟨a,sub_ne_zero.mpr ha⟩)
  obtain ⟨g,hg⟩ := orbit_value x y h b
  exact (hb g (Finset.mem_univ _)).1 (sub_eq_zero.mpr hg)

abbrev forget (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (ι : Type) [Fintype ι] [DecidableEq ι] :=
  spec (algebraMap (invariantRing k A ι) (ProductAlgebra k A ι))

theorem permute_projection (g : Equiv.Perm ι) (j : ι) :
    spec (permute g).toRingHom ≫ projection k A ι j = projection k A ι (g j) := by
  rw [projection,spec_comp]
  exact congrArg spec (RingHom.ext fun c => permute_coord k A ι g j c)

theorem local_fibre [Nonempty ι] [CharZero k] (x y : space L ⟶ space B₀) :
    x ≫ forget k A ι = y ≫ forget k A ι ↔
      ∃ g : Equiv.Perm ι, ∀ j, y ≫ projection k A ι j = x ≫ projection k A ι (g j) := by
  constructor
  · intro h
    let l := (Spec.preimage x).hom
    let m := (Spec.preimage y).hom
    have hl : spec l = x := Spec.map_preimage _
    have hm : spec m = y := Spec.map_preimage _
    rw [← hl,← hm,forget,spec_comp,spec_comp] at h
    letI : Algebra k L := (l.comp (algebraMap k B₀)).toAlgebra
    haveI : CharZero L := Algebra.charZero_of_charZero k L
    obtain ⟨g,hg⟩ := orbit_map l m (congrArg CommRingCat.Hom.hom (Spec.map_injective h))
    refine ⟨g,fun j => ?_⟩
    have he : x ≫ spec (permute g).toRingHom = y := by
      rw [← hl,← hm,spec_comp,show l.comp (permute g).toRingHom = m from RingHom.ext hg]
    rw [← permute_projection g j,← Category.assoc,he]
  rintro ⟨g,hg⟩
  let r := affine_universal (ι := ι) (k := k) (A := A)
  have e : y = x ≫ spec (permute g).toRingHom := by
    have hj (j : ι) : y ≫ projection k A ι j =
        (x ≫ spec (permute g).toRingHom) ≫ projection k A ι j := by
      rw [Category.assoc,permute_projection,hg]
    apply r.ext _ hj
    obtain ⟨j⟩ := ‹Nonempty ι›
    rw [← r.over j,← Category.assoc y,← Category.assoc (x ≫ _),hj]
  have h : (permute g).toRingHom.comp (algebraMap D₀ B₀) = algebraMap D₀ B₀ :=
    RingHom.ext fun a => a.property g
  rw [e,Category.assoc,forget,spec_comp,h]

end Atlas
end
end ConjectureE.Symmetric
