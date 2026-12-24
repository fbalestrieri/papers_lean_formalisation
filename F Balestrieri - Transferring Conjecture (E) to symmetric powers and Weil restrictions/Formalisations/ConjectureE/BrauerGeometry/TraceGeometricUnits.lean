import ConjectureE.BrauerGeometry.TraceRationalDegree
import ConjectureE.ComparisonTheory.TopKummerExact

/-! # Units on a finite type variety with vanishing first Kummer cohomology -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open RootTrace
variable [CharZero k] (p : X ⟶ space k)

omit [CharZero k] in
theorem algebraic_scalar [IsAlgClosed k] [IsDomain A] [Algebra k A]
    (x : A) (hx : IsAlgebraic k x) : ∃ t : k, algebraMap k A t = x := by
  obtain ⟨t,ht⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := k) (K := integralClosure k A)).2 ⟨x,hx.isIntegral⟩
  exact ⟨t,congrArg Subtype.val ht⟩

omit [CharZero k] in
theorem scalar_of_roots [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X]
    [LocallyOfFiniteType p] [IsSeparated p] (x : Γ(X,⊤)) (h : ∀ n : ℕ, 0 < n → ∃ y : Γ(X,⊤), y^n = x) :
    ∃ t : k, scalar p t = x := by
  obtain ⟨C,j,hj,u,_⟩ := Scheme.exists_Spec_apply_eq (genericPoint X)
  haveI : Nonempty (Spec C) := ⟨u⟩
  haveI : IsDomain C := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion j)
  let f := (Spec.preimage (j ≫ p)).hom
  have hf : spec f = j ≫ p := Spec.map_preimage _
  letI : Algebra k C := f.toAlgebra
  haveI : Algebra.FiniteType k C := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom f)).mp (by change LocallyOfFiniteType (spec f); rw [hf]; infer_instance)
  let i := j.appTop ≫ (Scheme.ΓSpecIso C).hom
  haveI : IsDominant j := ⟨(show IsOpen (Set.range j) from j.isOpenEmbedding.isOpen_range).dense
    ⟨j u,u,rfl⟩⟩
  haveI := IsSchemeTheoreticallyDominant.of_isDominant j
  haveI : QuasiCompact (j ≫ p) := quasiCompact_of_compactSpace _
  haveI := QuasiCompact.of_comp j p
  have hi : Function.Injective i.hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso C).hom).1.comp (j.app_injective ⊤)
  obtain ⟨t,ht⟩ := algebraic_scalar (k := k) (i.hom x) (algebraic_of_roots k _ (by
    intro n hn
    obtain ⟨y,hy⟩ := h n hn
    exact ⟨i.hom y,by rw [← map_pow,hy]⟩))
  refine ⟨t,hi ?_⟩
  have he : (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ i = CommRingCat.ofHom f := by
    unfold i
    rw [← Category.assoc p.appTop,← Scheme.Hom.comp_appTop,← hf,
      ← Category.assoc]
    erw [← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f),Category.assoc,Iso.inv_hom_id,
      Category.comp_id]
  exact (ConcreteCategory.congr_hom he t).trans ht

theorem geometric_unit [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X]
    [LocallyOfFiniteType p] [IsSeparated p] (hz : ∀ n : ℕ, 0 < n → Subsingleton (H X n 1)) (v : Γ(X,⊤)ˣ) :
    ∃ t : k, scalar p t = v.val := by
  apply scalar_of_roots p
  intro n hn
  haveI := power_epi p hn
  obtain ⟨b,hb⟩ := ComparisonTheory.TopSurface.zero_kummer (n := n) v ((hz n hn).elim _ _)
  exact ⟨b.val,by rw [← Units.val_pow_eq_pow_val,hb]⟩

end
end ConjectureE.BrauerGeometry.Trace
