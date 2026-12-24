import ConjectureE.BrauerGeometry.QuotientSmoothConductor
import ConjectureEGeometry.MarkedFibre

/-! # The regular representation on the free locus of a symmetric power -/

namespace ConjectureE.BrauerGeometry.Quotient
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3500

open Polynomial
variable {k A : Type} [Field k] [CommRing A]

open ConjectureEGeometry.AffineSymmetricPower
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Algebra k A]
local notation "G" => Equiv.Perm ι
local notation "W" => ProductAlgebra k A ι
local notation "D" => invariantRing k A ι
local notation "V" => ProductAlgebra k (ProductAlgebra k A ι) (Equiv.Perm ι)
local notation "E" => invariantRing k (ProductAlgebra k A ι) (Equiv.Perm ι)

def orbit : V →ₐ[k] W := evaluate (fun σ : G => permute σ)

local notation "ω" => (orbit (k := k) (A := A) (ι := ι))

theorem orbit_perm (τ : G) : (permute τ).comp (orbit (k := k) (A := A)) =
    orbit.comp (permute (Equiv.mulLeft τ)) := by
  apply PiTensorProduct.algHom_ext
  intro σ
  apply AlgHom.ext
  intro b
  change permute τ (ω (coord k W G σ b)) = ω (permute (Equiv.mulLeft τ) (coord k W G σ b))
  rw [permute_coord]
  simp only [orbit,coord,evaluate_single]
  exact (DFunLike.congr_fun (permute_mul k A ι τ σ) b).symm

def orbitFixed : E →ₐ[k] D := (orbit.comp (E).val).codRestrict D (by
  intro a τ
  change ((permute τ).comp ω) a.val = ω a.val
  rw [orbit_perm,AlgHom.comp_apply,a.property])

variable (b : ProductAlgebra k A ι)

local notation "Ω" => (orbitFixed (k := k) (A := A) (ι := ι))

def orbitPolynomial : D[X] :=
  (characteristic (k := k) (ι := G) b).map (Ω).toRingHom

def orbitDiscriminant : D := Ω (discriminant (k := k) (ι := G) b)

theorem orbit_map : (orbitPolynomial b).map (algebraMap D W) =
    ∏ σ : G, (X - C (permute σ b)) := by
  have maps : (algebraMap D W).comp (Ω).toRingHom =
      (ω).toRingHom.comp (algebraMap E V) := RingHom.ext fun _ => rfl
  rw [orbitPolynomial,Polynomial.map_map,maps,← Polynomial.map_map,characteristic_map]
  change (∏ σ : G, (X - C (coord k W G σ b))).map (ω).toRingHom = _
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    AlgHom.toRingHom_eq_coe,RingHom.coe_coe,orbit,coord,evaluate_single]

theorem orbit_monic : (orbitPolynomial b).Monic := (characteristic_monic b).map _

theorem orbit_root : aeval b (orbitPolynomial b) = 0 := by
  rw [aeval_def,← eval_map,orbit_map]
  simp only [eval_prod,eval_sub,eval_X,eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by rw [permute_one,AlgHom.id_apply,sub_self])

def orbitRoot : AdjoinRoot (orbitPolynomial b) →ₐ[D] W :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId D W) b (orbit_root b)

theorem orbit_multiple (c : W) :
    ∃ a, orbitRoot b a = algebraMap D W (orbitDiscriminant b) * c := by
  obtain ⟨P,hP⟩ := exists_interpolating_polynomial (k := k) (A := W) (1 : G) b
    (markedCoordinate k W G 1 c)
  refine ⟨AdjoinRoot.mk _ (P.map (Ω).toRingHom),?_⟩
  have h := congrArg ω hP
  change (ω).toRingHom ((P.map (algebraMap E V)).eval (coord k W G 1 b)) =
    (ω).toRingHom (algebraMap E V (discriminant (k := k) (ι := G) b) * coord k W G 1 c) at h
  rw [eval_map,Polynomial.hom_eval₂,map_mul] at h
  have ho (x : W) : (ω).toRingHom (coord k W G 1 x) = x := by
    simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,orbit,coord,evaluate_single,
      permute_one,AlgHom.id_apply]
  rw [ho,ho] at h
  change aeval b (P.map (Ω).toRingHom) = _
  rw [aeval_def,eval₂_map]
  exact h

theorem orbit_injective [IsDomain (ProductAlgebra k A ι)]
    (hb : Function.Injective fun σ : G => permute σ b) :
    Function.Injective (orbitRoot b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective y
  change aeval b P = 0 at hy
  rw [aeval_def] at hy
  apply AdjoinRoot.mk_eq_zero.mpr
  apply (Polynomial.map_dvd_map (algebraMap D W) Subtype.val_injective (orbit_monic b)).mp
  rw [orbit_map]
  by_cases hp : P.map (algebraMap D W) = 0
  · rw [hp]
    exact dvd_zero _
  let f := fun σ : G => permute σ b
  let s := (Finset.univ : Finset G).val.map f
  have hn : s.Nodup := Multiset.Nodup.map hb Finset.univ.nodup
  have hid : (∏ σ : G, (X - C (permute σ b))) = (s.map fun a => X - C a).prod := by
    dsimp [s,f]
    rw [Multiset.map_map]
    rfl
  rw [hid,Multiset.prod_X_sub_C_dvd_iff_le_roots hp,Multiset.le_iff_subset hn]
  intro a ha
  obtain ⟨σ,_,rfl⟩ := Multiset.mem_map.mp ha
  apply (Polynomial.mem_roots hp).mpr
  have he := congrArg (permute σ (k := k) (A := A)).toRingHom hy
  rw [Polynomial.hom_eval₂,map_zero] at he
  have em : (permute σ (k := k) (A := A)).toRingHom.comp (algebraMap D W) =
      algebraMap D W := RingHom.ext fun x => x.property σ
  rw [em] at he
  exact (eval_map _ _).trans he

theorem orbit_smooth [IsDomain (ProductAlgebra k A ι)]
    [Algebra.FiniteType k (invariantRing k A ι)] [Algebra.Smooth k (ProductAlgebra k A ι)]
    (hb : Function.Injective fun σ : G => permute σ b) :
    Algebra.Smooth k (Localization.Away (orbitDiscriminant b)) := by
  apply smooth_conductor _ (orbit_monic b) _ _ (orbit_injective b hb) _ (orbit_multiple b)
  rw [← (orbit_monic b).natDegree_map (algebraMap D W),orbit_map]
  simpa using Fintype.card_pos (α := G)

end
end ConjectureE.BrauerGeometry.Quotient
