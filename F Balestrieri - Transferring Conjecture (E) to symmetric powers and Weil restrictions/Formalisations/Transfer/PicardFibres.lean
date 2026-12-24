import Transfer.PicardSplit

/-! # Detection on one distinguished conjugate fibre -/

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

variable {k E F : Type} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    {X : Scheme.{0}} {p : X ⟶ space k} {n : ℕ}
    {T : (scalarExtension E p).Etale} {l : T ⟶ topTest _} {r : Label n → (T ⟶ T)}

section
variable {M : Type} [Field M] [NumberField E] [NumberField M]
    [Algebra F M]

/-- Embeddings in the common splitting field, one per conjugate. -/
def conjugateEmbedding (M : Type) [Field M] [NumberField M] [Algebra F M]
    (a : E →ₐ[k] F) : E →ₐ[ℚ] M :=
  ((algebraMap F M).comp a.toRingHom).toRatAlgHom

omit [Algebra E F] [IsScalarTower k E F] in
theorem conjugateEmbedding_injective :
    Function.Injective (conjugateEmbedding (k := k) (E := E) (F := F) M) :=
  fun _ _ h => AlgHom.ext fun x => (algebraMap F M).injective (DFunLike.congr_fun h x)

variable [Module.Finite k E] [IsGalois k E] [FiniteDimensional F M] [IsGalois F M]

/-- Choose the lift of the distinguished conjugate beforehand, so that
the character at one specified Galois element is fixed. -/
theorem fibres_with_character (t : Torsor l r) (g : Gal(M/F)) (c : Label n)
    (x : space F ⟶ scalarExtension E p) (hx : x ≫ extensionStructure E p = fieldExtensionMap F)
    (z : space M ⟶ T.left) (hz : z ≫ T.hom = spec (algebraMap F M) ≫ x)
    (he : z ≫ (r c).left = spec g.toAlgHom.toRingHom ≫ z)
    (ht : ∀ a : E →ₐ[k] F, ∃ y : space M ⟶ T.left,
      y ≫ T.hom = spec (algebraMap F M) ≫ conjugatePoint x hx a) :
    ∃ χ : (E →ₐ[k] F) → Gal(M/F) →* Label n, χ (IsScalarTower.toAlgHom k E F) g = c ∧
      Nonempty (Fibres (extensionStructure E p) r (conjugateEmbedding M) χ
        (x ≫ extensionProjection E p) (finiteFlatBrauerTrace (extensionProjection E p))) := by
  classical
  let i := IsScalarTower.toAlgHom k E F
  have H (a : E →ₐ[k] F) : ∃ y : space M ⟶ T.left,
      y ≫ T.hom = spec (algebraMap F M) ≫ conjugatePoint x hx a ∧ (a = i → y = z) := by
    by_cases h : a = i
    · exact ⟨z,by rw [h,conjugatePoint_id,hz],fun _ => rfl⟩
    obtain ⟨y,hy⟩ := ht a
    exact ⟨y,hy,fun h' => (h h').elim⟩
  choose j hj hj' using H
  choose χ hχ using fun a => point_character t (conjugatePoint x hx a) (j a) (hj a)
  refine ⟨χ,t.free_scheme (j i) ?_,⟨fibres_of_split _ (on_base x hx) CyclicDetection.split
    (conjugateEmbedding M) ?_ χ (conjugatePoint x hx) (conjugatePoint_fst x hx)
    (conjugatePoint_snd x hx) j hj hχ⟩⟩
  · have eq := hχ i g
    rw [hj' i rfl] at eq
    change j i ≫ (r (χ i g)).left = j i ≫ (r c).left
    rw [hj' i rfl,eq,he]
  · intro a
    rw [rho_split]
    exact spec_comp a.toRingHom (algebraMap F M)

/-- Over a common splitting field, one connected fibre and one rational
lift already contradict finiteness of the algebraic quotient. -/
theorem infinite_of_lifts [CharZero k] [NumberField F] [IsGalois ℚ M]
    [IsScalarTower ℚ F M] [NeZero n] (t : Torsor l r) (hn : 1 < n) (g : Gal(M/F))
    (x : space F ⟶ scalarExtension E p) (hx : x ≫ extensionStructure E p = fieldExtensionMap F)
    (z : space M ⟶ T.left) (hz : z ≫ T.hom = spec (algebraMap F M) ≫ x)
    (he : z ≫ (r (Multiplicative.ofAdd 1)).left = spec g.toAlgHom.toRingHom ≫ z)
    (y : space F ⟶ T.left) (hy : (y ≫ T.hom) ≫ extensionStructure E p = fieldExtensionMap F)
    (ht : ∀ a : E →ₐ[k] F, ∃ w : space M ⟶ T.left,
      w ≫ T.hom = spec (algebraMap F M) ≫ conjugatePoint x hx a)
    (hu : ∀ a : E →ₐ[k] F, ∃ w : space M ⟶ T.left,
      w ≫ T.hom = spec (algebraMap F M) ≫ conjugatePoint (y ≫ T.hom) hy a) :
    Infinite (algebraicModulo p) := by
  obtain ⟨χ,hχ,⟨fx⟩⟩ := fibres_with_character t g _ x hx z hz he ht
  let v := spec (algebraMap F M) ≫ y
  have hv : v ≫ (r 1).left = spec g.toAlgHom.toRingHom ≫ v := by
    rw [t.id]
    change v ≫ 𝟙 _ = _
    rw [Category.comp_id]
    unfold v
    rw [← Category.assoc,spec_comp]
    exact congrArg (fun f : F →+* M => spec f ≫ y) g.toAlgHom.comp_algebraMap.symm
  obtain ⟨ξ,hξ,⟨fy⟩⟩ := fibres_with_character t g _ (y ≫ T.hom) hy v (Category.assoc ..) hv hu
  exact infinite_algebraic_of_fibres p _ _ ((on_base x hx).trans (on_base (y ≫ T.hom) hy).symm)
    t hn (conjugateEmbedding M) conjugateEmbedding_injective χ ξ (IsScalarTower.toAlgHom k E F) g
    (fun z => g.commutes (algebraMap E F z)) hχ hξ fx fy
end

end
end ConjectureE.Transfer.CyclicDetection
