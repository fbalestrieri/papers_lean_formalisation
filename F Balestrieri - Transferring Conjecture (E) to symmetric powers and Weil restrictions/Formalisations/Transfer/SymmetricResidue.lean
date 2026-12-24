import Transfer.ExtensionsCycles

/-! Residue fields of a reduced configuration and the points obtained by
matching each field to the specified local factor. -/

open AlgebraicGeometry CategoryTheory
namespace ConjectureE.Transfer.Symmetric
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000

variable {F : Type} [Field F] {X Y : Scheme.{0}}
    (p : X ⟶ Spec (.of F)) [IsProper p] (Z : Finset (ClosedPoint X))
    (q : Y ⟶ Spec (.of F)) [IsProper q] (a : X ≅ Y)

abbrev residueFields (p : X ⟶ Spec (.of F)) (Z : Finset (ClosedPoint X)) :=
  ∀ i : Z, Disc.Residue p i.val

theorem dimension_fields : (Module.finrank F (residueFields p Z) : ℤ) =
    degree p (reduced Z) := by
  unfold residueFields
  rw [reduced, map_sum, ← Finset.sum_coe_sort, Module.finrank_pi_fintype,
    Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [degree_point]
  rfl

variable {J : Type} [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra F (E j)]
  [∀ j, Module.Finite F (E j)]

structure Matches (f : residueFields p Z ≃ₐ[F] (∀ j, E j))
    (x : ∀ j, RationalPoint (structureMap (E j) q)) where
  index : J ≃ ↥Z
  iso : ∀ j, Disc.Residue p (index j).val ≃ₐ[F] E j
  factor : ∀ j z, f z j = iso j (z (index j))
  point_eq : ∀ j, (x j).val ≫ projection (E j) q ≫ a.inv =
    Spec.map (CommRingCat.ofHom (iso j).toRingEquiv.toRingHom) ≫ Disc.embed p (index j).val

theorem match_cycle (ha : a.hom ≫ q = p) (f : residueFields p Z ≃ₐ[F] (∀ j, E j)) :
    letI := LocallyOfFiniteType.jacobsonSpace q
    ∃ x : ∀ j, RationalPoint (structureMap (E j) q),
      Nonempty (Matches p Z q a E f x) ∧
        ∑ j, norm (E j) q (sectionCycle _ (x j).val (x j).property) =
          push a.hom (reduced Z) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  letI := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨σ, e, he⟩ := match_field_factors f
  let b (j : J) := Disc.embed p (σ j).val
  have hb (j) : b j ≫ p = toBase F _ := Disc.embed_over p _
  let t (j) := Spec.map (CommRingCat.ofHom (e j).toRingEquiv.toRingHom) ≫ b j
  have ht (j) : t j ≫ p = toBase F _ := by
    unfold t
    rw [Category.assoc, hb, spec_equiv]
  have hu (j) : (t j ≫ a.hom) ≫ q = toBase F _ := by rw [Category.assoc, ha, ht]
  let x (j : J) : RationalPoint (structureMap (E j) q) :=
    ⟨liftPoint q (t j ≫ a.hom) (hu j), CategoryTheory.Limits.pullback.lift_snd _ _ _⟩
  refine ⟨x, ⟨⟨σ, e, he, ?_⟩⟩, ?_⟩
  · intro j
    have h : (x j).val ≫ projection (E j) q = t j ≫ a.hom :=
      CategoryTheory.Limits.pullback.lift_fst ..
    rw [← Category.assoc, h, Category.assoc, a.hom_inv_id, Category.comp_id]
  · have H : ∑ j, point (σ j).val = reduced Z :=
      (σ.sum_comp (fun i => point i.val)).trans (Finset.sum_coe_sort Z point)
    rw [← H, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hz : fieldCycle p (t j) (ht j) = point (σ j).val :=
      (fieldCycle_equiv p (b j) (hb j) (e j)).trans (fieldCycle_residue p (σ j).val)
    rw [← hz, push_fieldCycle p q a.hom ha]
    exact norm_liftPoint q (t j ≫ a.hom) (hu j)

end
end ConjectureE.Transfer.Symmetric
