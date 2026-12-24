import Transfer.PicardAlgebraic

/-! # Simultaneous lifts over a finite normal extension -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.CyclicDetection
open SheafLift SheafLift.Cyclic Infinitesimal Brauer ProjectiveWeil WeilEvaluation
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] field_etale inverse_left inverse_additive Weil.projection_lfp

open IntermediateField

variable {k L : Type} [Field k] [CharZero k] [Field L]

/-- Every embedding of a finite extension into the algebraic closure is
supported on a single finite Galois level. -/
theorem level_of_hom [Algebra k L] [FiniteDimensional k L]
    (j : L →ₐ[k] AlgebraicClosure k) :
    ∃ M : Level k, ∀ x, j x ∈ M.toIntermediateField := by
  let Ω := AlgebraicClosure k
  haveI : IsGalois k Ω := { }
  obtain ⟨s,hs,h⟩ := fg_def.mp (fg_top k L)
  haveI : Finite (j '' s) := (hs.image j).to_subtype
  let M : Level k := FiniteGaloisIntermediateField.adjoin k (j '' s)
  have hd : ⊤ ≤ M.toIntermediateField.comap j := by
    rw [← h,adjoin_le_iff]
    exact fun x hx => FiniteGaloisIntermediateField.subset_adjoin k _ ⟨x,hx,rfl⟩
  exact ⟨M,fun x => hd (show x ∈ (⊤ : IntermediateField k L) from trivial)⟩

variable {I B : Type} [Fintype I] [Field B] [NumberField B]

/-- Embed all the residue fields of the chosen lifts together, with the
same restriction on B. Normality is needed over ℚ for the arithmetic test. -/
theorem level_for_all (D : I → Type) [∀ i, Field (D i)]
    [∀ i, Algebra B (D i)] [∀ i, Module.Finite B (D i)] :
    ∃ (M : Level ℚ) (l : B →ₐ[ℚ] M) (u : ∀ i, D i →+* M),
      ∀ i, (u i).comp (algebraMap B (D i)) = l.toRingHom := by
  let Ω := AlgebraicClosure ℚ
  let j : B →ₐ[ℚ] Ω := IsAlgClosed.lift
  letI : Algebra B Ω := j.toAlgebra
  haveI : IsScalarTower ℚ B Ω := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  letI (i : I) : Algebra ℚ (D i) := Algebra.compHom (D i) (algebraMap ℚ B)
  haveI (i : I) : IsScalarTower ℚ B (D i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI (i : I) : Module.Finite ℚ (D i) := Module.Finite.trans B _
  let f (i : I) : D i →ₐ[B] Ω := IsAlgClosed.lift
  let g (i : I) := (f i).restrictScalars ℚ
  obtain ⟨N,hN⟩ := level_of_hom j
  choose A hA using fun i => level_of_hom (g i)
  haveI : IsGalois ℚ Ω := { }
  let M : Level ℚ := N ⊔ Finset.univ.sup A
  have hj : ∀ x, j x ∈ M.toIntermediateField := fun x =>
    (show N.toIntermediateField ≤ M.toIntermediateField from le_sup_left) (hN x)
  have hg (i : I) : ∀ x, g i x ∈ M.toIntermediateField := fun x =>
    (show (A i).toIntermediateField ≤ M.toIntermediateField from
      (Finset.le_sup (f := A) (Finset.mem_univ i)).trans le_sup_right) (hA i x)
  refine ⟨M,j.codRestrict M.toIntermediateField.toSubalgebra hj,
    fun i => ((g i).codRestrict M.toIntermediateField.toSubalgebra (hg i)).toRingHom,?_⟩
  intro i
  exact RingHom.ext fun x => Subtype.ext ((f i).commutes x)

variable {S : Scheme.{0}} {U : S.Etale}

/-- Simultaneously lift finitely many B-points along a finite étale
surjection over a common extension Galois over the rationals. -/
theorem lifts_at_level [IsFinite U.hom] [Surjective U.hom]
    (x : I → (space B ⟶ S)) :
    ∃ (M : Level ℚ) (l : B →ₐ[ℚ] M), ∀ i,
      ∃ z : space M ⟶ U.left, z ≫ U.hom = spec l.toRingHom ≫ x i := by
  let V (i : I) := pullback U.hom (x i)
  let a (i : I) := pullback.fst U.hom (x i)
  let b (i : I) := pullback.snd U.hom (x i)
  haveI (i : I) : Nonempty (V i) := by
    obtain ⟨z,_⟩ := (b i).surjective (IsLocalRing.closedPoint B)
    exact ⟨z⟩
  let c (i : I) := Classical.choice (ZeroCycle.closed_exists (b i))
  let D (i : I) : Type := (V i).residueField (c i).val
  letI (i : I) : Field (D i) := inferInstanceAs (Field ((V i).residueField (c i).val))
  letI (i : I) : Algebra B (D i) := (residueMap (b i) (c i).val).toAlgebra
  haveI (i : I) : Module.Finite B (D i) := residueMap_finite (b i) (c i)
  obtain ⟨M,l,u,hu⟩ := level_for_all (B := B) D
  refine ⟨M,l,fun i => ⟨spec (u i) ≫ (V i).fromSpecResidueField (c i).val ≫ a i,?_⟩⟩
  have ha : a i ≫ U.hom = b i ≫ x i := pullback.condition
  have hb : (V i).fromSpecResidueField (c i).val ≫ b i = spec (algebraMap B (D i)) :=
    ZeroCycle.residue_over_base (b i) (c i)
  rw [Category.assoc,Category.assoc,ha,← Category.assoc _ (b i),hb,← Category.assoc,
    spec_comp,hu]

end
end ConjectureE.Transfer.CyclicDetection
