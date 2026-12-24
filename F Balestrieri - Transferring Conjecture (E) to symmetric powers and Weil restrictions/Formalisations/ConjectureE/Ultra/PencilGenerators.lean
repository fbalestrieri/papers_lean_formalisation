import ConjectureE.Ultra.AffineSpecialization
import ConjectureE.Ultra.PencilParameters

/-! # Generators and rational points after a change of base field -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Pencil
variable {F L : Type} [Field F] [Field L] [Algebra F L]

variable {E K : Type} [Field E] [Field K] [Algebra K E]

def PointsUpTo (F : Type) [Field F] (n : ℕ) :=
  ∀ (A : Type) [CommRing A] [Algebra F A] [IsDomain A], UniversalDomain F A →
    ∀ s : Finset A, s.card ≤ n → Algebra.adjoin F (↑s : Set A) = ⊤ → DensePoints F A

theorem generators (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra K L] (t : Finset L) :
    ∃ s : Finset (E ⊗[K] (Algebra.adjoin K (↑t : Set L))), s.card ≤ t.card ∧
      Algebra.adjoin E (↑s : Set (E ⊗[K] (Algebra.adjoin K (↑t : Set L)))) = ⊤ := by
  classical
  let D := Algebra.adjoin K (↑t : Set L)
  let B := E ⊗[K] D
  let j : D →ₐ[K] B := Algebra.TensorProduct.includeRight
  let v (a : t) : D := ⟨a.val,Algebra.subset_adjoin a.property⟩
  let s := t.attach.image (fun a => j (v a))
  have hs : s.card ≤ t.card := Finset.card_image_le.trans Finset.card_attach.le
  let C := Algebra.adjoin E (↑s : Set B)
  have he (z : D) : j z ∈ C := by
    obtain ⟨a,ha⟩ := z
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      apply Algebra.subset_adjoin
      exact (Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_attach _ _,rfl⟩)
    | algebraMap a =>
      change j (algebraMap K D a) ∈ C
      rw [AlgHom.commutes,IsScalarTower.algebraMap_apply K E B]
      exact C.algebraMap_mem _
    | add a b ha hb ia ib =>
      change j ((⟨a,ha⟩ : D) + ⟨b,hb⟩) ∈ C
      rw [map_add]
      exact C.add_mem ia ib
    | mul a b ha hb ia ib =>
      change j ((⟨a,ha⟩ : D) * ⟨b,hb⟩) ∈ C
      rw [map_mul]
      exact C.mul_mem ia ib
  refine ⟨s,hs,eq_top_iff.mpr fun z hzt => ?_⟩
  clear hzt
  change z ∈ C
  induction z using TensorProduct.induction_on with
  | zero => exact C.zero_mem
  | add z w hz hw => exact C.add_mem hz hw
  | tmul a b =>
    have h : a ⊗ₜ[K] b = algebraMap E B a * j b := by
      change _ = (a ⊗ₜ[K] (1:D)) * ((1:E) ⊗ₜ[K] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [h]
    exact C.mul_mem (C.algebraMap_mem _) (he b)

variable {A : Type} [CommRing A] [Algebra F A] [Algebra.FiniteType F A]
    [Algebra F K] [Algebra K L] {n : ℕ}

omit [Algebra F L] in
theorem specialize_adjoin (t : Finset L) (ht : t.card ≤ n)
    (u : UniversalDomain K L) (d : PointsUpTo E n)
    (sp : Specializes ((algebraMap K E).comp (algebraMap F K)))
    (f : A →+* L) (hf : Function.Injective f)
    (hc : f.comp (algebraMap F A) = (algebraMap K L).comp (algebraMap F K))
    (h : ∀ a, f a ∈ Algebra.adjoin K (↑t : Set L)) :
    DensePoints F A := by
  let D := Algebra.adjoin K (↑t : Set L)
  let B := E ⊗[K] D
  let j : D →ₐ[K] B := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K E).injective
  let g : A →+* D := f.codRestrict D.toSubring h
  have hg : Function.Injective g := fun _ _ e => hf (congrArg Subtype.val e)
  have he (a) : g (algebraMap F A a) = algebraMap K D (algebraMap F K a) :=
    Subtype.ext (DFunLike.congr_fun hc a)
  have hD := u.of_injective D.val Subtype.val_injective
  haveI : IsDomain B := hD E
  obtain ⟨s,hs,eq⟩ := generators K E t
  intro w hw
  obtain ⟨φ,hφ⟩ := d B (hD.baseChange E) s (hs.trans ht) eq (j (g w))
    ((map_ne_zero_iff j hj).mpr ((map_ne_zero_iff g hg).mpr hw))
  refine sp (φ.toRingHom.comp (j.toRingHom.comp g)) ?_ w hφ
  apply RingHom.ext
  intro a
  change φ (j (g (algebraMap F A a))) = algebraMap K E (algebraMap F K a)
  rw [he,AlgHom.commutes,IsScalarTower.algebraMap_apply K E B,AlgHom.commutes,
    Algebra.algebraMap_self_apply]

end Pencil
end
end ConjectureE.Ultra
