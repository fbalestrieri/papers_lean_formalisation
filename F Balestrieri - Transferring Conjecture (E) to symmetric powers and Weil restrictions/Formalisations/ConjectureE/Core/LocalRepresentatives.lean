import ConjectureE.ZeroCycle.Effective

/-! # Representatives of prescribed local degree

Any integer lifting the modified degree is realized by a cycle in
the given class. At a real place change the degree by an even integer
using a norm from a complex point. At a complex place all degrees occur.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
namespace ConjectureE
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace ZeroCycle

universe u
variable {k L : Type u} [Field k] [Field L] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] [Nonempty X]

include p in
theorem closed_exists : Nonempty (ClosedPoint X) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  exact (dense_iff_closure_eq.mpr (closure_closedPoints (X := X))).nonempty.to_subtype

omit [IsProper p] in
theorem nonempty_extended (L : Type u) [Field L] [Algebra k L] :
    Nonempty (extended L p) := by
  letI : Surjective (toBase k L) := ⟨Function.surjective_to_subsingleton _⟩
  haveI : Surjective (projection L p) := inferInstanceAs (Surjective (pullback.fst p (toBase k L)))
  obtain ⟨x,_⟩ := (projection L p).surjective (Classical.arbitrary X)
  exact ⟨x⟩

theorem point_algClosed (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L] :
    ∃ x : Spec (.of L) ⟶ X, x ≫ p = toBase k L := by
  obtain ⟨x⟩ := closed_exists p
  let F : Type u := X.residueField x.val
  letI : Algebra k F := (residueMap p x.val).toAlgebra
  letI : Module.Finite k F := residueMap_finite p x
  let e : F →ₐ[k] L := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecResidueField x.val,?_⟩
  have eq : X.fromSpecResidueField x.val ≫ p = toBase k F := residue_over_base p x
  rw [Category.assoc, eq, toBase, toBase, ← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  exact e.commutes a

end ZeroCycle

namespace Adelic
open ZeroCycle
variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) [IsProper p] [Nonempty X]

theorem real_representative {Y : Scheme.{0}} (s : Y ⟶ Spec (.of ℝ)) [IsProper s] [Nonempty Y]
    (x : CH0.RealModified s) (d : ℤ)
    (hd : CH0.RealModified.parity s x = ModN.mkQ 2 d) :
    ∃ z, CH0.ModNorm.ofCycle ℂ s z = x ∧ degree s z = d := by
  obtain ⟨z,rfl⟩ := CH0.ModNorm.surjective ℂ s x
  rw [CH0.RealModified.parity_ofCycle] at hd
  obtain ⟨r,hr⟩ := (mkQ_eq_iff _ _ _).mp hd.symm
  obtain ⟨u,hu⟩ := point_algClosed s ℂ
  have he : CH0.ModNorm.ofCycle ℂ s (fieldCycle s u hu) = 0 := by
    rw [← norm_liftPoint s u hu]
    exact CH0.ModNorm.norm_zero ℂ s _
  refine ⟨z + r • fieldCycle s u hu, ?_, ?_⟩
  · rw [map_add, map_zsmul, he, smul_zero, add_zero]
  · rw [map_add, map_zsmul, degree_fieldCycle, Complex.finrank_real_complex, zsmul_eq_mul,
      Int.cast_id, mul_comm, ← nsmul_eq_mul, ← hr, add_sub_cancel]

theorem representative (v : Place k) (x : Local p v) (d : ℤ) (hx : (degrees p).Lifts v x d) :
    ∃ z, localClass p v z = x ∧ degree (over p v) z = d := by
  haveI : Nonempty (localScheme p v) := nonempty_extended p _
  cases v with
  | finite v =>
    obtain ⟨z,rfl⟩ := localClass_surjective p (.finite v) x
    exact ⟨z,rfl,hx.1 trivial⟩
  | real v h => exact real_representative (over p (.real v h)) x d (hx.2 trivial)
  | complex v h =>
    let s := over p (.complex v h)
    obtain ⟨u,hu⟩ := point_algClosed s ℂ
    have e : u ≫ s = 𝟙 _ := hu.trans (toBase_self ℂ)
    refine ⟨d • sectionCycle s u e,@Subsingleton.elim CH0.ComplexModified.{0} inferInstance _ _,?_⟩
    rw [map_zsmul, degree_sectionCycle s, zsmul_eq_mul, Int.cast_id, mul_one]

end Adelic
end
end ConjectureE
