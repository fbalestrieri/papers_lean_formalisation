import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.Field

/-! # Formal smoothness of the generic fibre

Over a field, smoothness of the total space implies formal smoothness
over a separably generated intermediate field at any point where the
residue extension is separably generated. We use the Jacobi–Zariski
sequence followed by the local splitting criterion.
-/

open Algebra KaehlerDifferential TensorProduct IsLocalRing
open scoped KaehlerDifferential TensorProduct
namespace ConjectureE.GenericSmoothness
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable (k K B : Type) [CommRing k] [CommRing K] [CommRing B]
    [Algebra k K] [Algebra k B] [Algebra K B] [IsScalarTower k K B]

theorem smooth_of_split [FormallySmooth k B]
    (hs : ∃ l, l ∘ₗ mapBaseChange k K B = LinearMap.id) :
    FormallySmooth K B := by
  have hh : Function.Injective (mapBaseChange k K B) ∧
      ∃ l, (KaehlerDifferential.map k K B B) ∘ₗ l = LinearMap.id := by
    apply ((exact_mapBaseChange_map k K B).split_tfae'.out 0 1).mpr
    exact ⟨map_surjective k K B, hs⟩
  obtain ⟨hi,hl⟩ := hh
  refine (formallySmooth_iff K B).mpr
    ⟨(Module.Projective.iff_split_of_projective _ (map_surjective k K B)).mpr hl, ?_⟩
  suffices hh : ∀ x : H1Cotangent K B, x = 0 from
    ⟨fun x y => (hh x).trans (hh y).symm⟩
  intro x
  have he : H1Cotangent.δ k K B x = 0 := by
    apply hi
    rw [map_zero]
    exact (H1Cotangent.exact_δ_mapBaseChange k K B).apply_apply_eq_zero x
  obtain ⟨y,rfl⟩ := (H1Cotangent.exact_map_δ k K B x).mp he
  rw [Subsingleton.elim y 0, map_zero]

theorem injective_differentials [FormallySmooth K B] :
    Function.Injective (mapBaseChange k K B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (H1Cotangent.exact_δ_mapBaseChange k K B x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

variable (T : Type) [CommRing T] [Algebra k T] [Algebra K T] [Algebra B T]
    [IsScalarTower k K T] [IsScalarTower k B T] [IsScalarTower K B T]

theorem differentials_trans (w : Ω[K⁄k]) :
    KaehlerDifferential.map k k B T (KaehlerDifferential.map k k K B w) =
      KaehlerDifferential.map k k K T w := by
  have hh : ((KaehlerDifferential.map k k B T).restrictScalars K) ∘ₗ
      (KaehlerDifferential.map k k K B) = KaehlerDifferential.map k k K T := by
    ext x
    simp [IsScalarTower.algebraMap_apply K B T]
  exact DFunLike.congr_fun hh w

theorem tensor_differentials_trans (x : T ⊗[B] (B ⊗[K] Ω[K⁄k])) :
    mapBaseChange k B T (((mapBaseChange k K B).lTensor T) x) =
      mapBaseChange k K T ((AlgebraTensorModule.cancelBaseChange K B T T Ω[K⁄k]) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul t b =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add,map_add,hx,hy]
    | tmul a w =>
      simp only [LinearMap.lTensor_tmul, mapBaseChange_tmul,
        AlgebraTensorModule.cancelBaseChange_tmul, map_smul, differentials_trans k K B T]
      rw [smul_comm, smul_assoc]

theorem local_smooth [IsLocalRing B] [EssFiniteType k K] [EssFiniteType k B]
    [FormallySmooth k B] [FormallySmooth K (ResidueField B)] :
    FormallySmooth K B := by
  haveI : Module.Free B Ω[B⁄k] := Module.free_of_flat_of_isLocalRing
  apply smooth_of_split k
  rw [IsLocalRing.split_injective_iff_lTensor_residueField_injective]
  intro x y he
  apply (AlgebraTensorModule.cancelBaseChange K B (ResidueField B) (ResidueField B)
    Ω[K⁄k]).injective
  apply injective_differentials k
  rw [← tensor_differentials_trans, ← tensor_differentials_trans, he]

theorem over_perfect (k K B : Type) [CommRing k] [Field K] [PerfectField K] [CommRing B]
    [Algebra k K] [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    [IsLocalRing B] [EssFiniteType k K] [EssFiniteType k B] [FormallySmooth k B] :
    FormallySmooth K B := by
  haveI : EssFiniteType K B := .of_comp k K B
  haveI : EssFiniteType K (ResidueField B) :=
    .of_surjective (IsScalarTower.toAlgHom K B (ResidueField B)) residue_surjective
  haveI : FormallySmooth K (ResidueField B) := .of_perfectField
  exact local_smooth k K B

theorem stalk_criterion {k K B : Type} [CommRing k] [Field K] [CharZero K]
    [CommRing B] [IsLocalRing B] {f : k →+* K} {g : K →+* B}
    (hf : f.EssFiniteType) (hg : g.EssFiniteType)
    (hs : (g.comp f).FormallySmooth) : g.FormallySmooth := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := Algebra.compHom B f
  haveI : IsScalarTower k K B := .of_algebraMap_eq fun _ => rfl
  haveI : EssFiniteType k K := hf
  haveI : EssFiniteType K B := hg
  haveI : EssFiniteType k B := .comp k K B
  haveI : FormallySmooth k B := hs
  exact over_perfect k K B

end
end ConjectureE.GenericSmoothness
