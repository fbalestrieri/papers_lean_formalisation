import ConjectureEGeometry.WeilFamilies

/-! # Representability of Weil restriction for a projectively embedded target

The universal property holds on every test scheme, with compatibility under
arbitrary base change of the parameter. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureEGeometry.ProjectiveWeil
open WeilAffine WeilEvaluation SymmetricPowerCharts ZeroCycles
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K σ : Type u} [Field k] [Field K] [Algebra k K] {ι : Type u} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k K) {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)} [IsClosedImmersion i]
    {T : Scheme.{u}} (q : T ⟶ Spec (.of k))

private def restrictionTo {D B Y : Scheme.{u}} (q : D ⟶ B) (a : Y ⟶ D) : OverHom (a ≫ q) q := ⟨a,rfl⟩

/-- Two lifts with the same evaluation agree on a common affine refinement of their Weil charts. -/
theorem universalFamily_injective : Function.Injective (universalFamily b p (i := i) (t := q)) := by
  intro x y heq
  let D (j : ProjectiveChart i × ProjectiveChart i) : T.Opens :=
    (x.val ⁻¹ᵁ (chartInclusion b p j.1).opensRange) ⊓ (y.val ⁻¹ᵁ (chartInclusion b p j.2).opensRange)
  have hD (t : T) : ∃ j, t ∈ D j :=
    ⟨⟨(chartCover b p).idx (x.val t), (chartCover b p).idx (y.val t)⟩,
     (chartCover b p).covers (x.val t), (chartCover b p).covers (y.val t)⟩
  let C := refinedCover D hD
  apply Subtype.ext
  apply C.hom_ext
  intro a
  let u := restrictionTo q (C.f a)
  have ha (t : C.X a) := refinedCover_range D hD a ⟨t,rfl⟩
  have h := affine_uniqueness b p (C.f a ≫ q) (overComp u x) (overComp u y) (U := a.1.1) (V := a.1.2)
    (by rintro _ ⟨t,rfl⟩; exact (ha t).1) (by rintro _ ⟨t,rfl⟩; exact (ha t).2)
    (by rw [universalFamily_natural,universalFamily_natural,heq])
  exact congrArg Subtype.val h

private theorem equal_on_extended_cover {Y : Scheme.{u}} (C : T.OpenCover) (a c : scalarExtension K q ⟶ Y)
    (h : ∀ j, (extendOverHom K (restrictionTo q (C.f j))).val ≫ a = (extendOverHom K (restrictionTo q (C.f j))).val ≫ c) : a = c := by
  apply (Scheme.Pullback.openCoverOfLeft C q (fieldExtensionMap K)).hom_ext
  intro j
  have eq : (Scheme.Pullback.openCoverOfLeft C q (fieldExtensionMap K)).f j =
      (extendOverHom K (restrictionTo q (C.f j))).val := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst ..).trans (LocalBaseChange.map_projection K (C.f j) q).symm
    · rw [Scheme.Pullback.openCoverOfLeft_f, pullback.lift_snd, Category.comp_id]
      exact (LocalBaseChange.map_structure K (C.f j) q).symm
  rw [eq]; exact h j

/-- Finite fibres of the parameter projection admit simultaneous projective affine charts. -/
theorem universalFamily_surjective [Infinite K] : Function.Surjective (universalFamily b p (i := i) (t := q)) := by
  classical
  letI : Module.Finite k K := Module.Finite.of_basis b
  intro z
  let D (U : ProjectiveChart i) := chartLocus K q z.val U.val
  have hD (x : T) : ∃ j, x ∈ D j := by
    have H := chartLocus_cover K q z.val i
    have hx : x ∈ ⨆ j, D j := by rw [show (⨆ j, D j) = ⊤ from H]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp hx
  let C := refinedCover D hD
  let u (a : C.I₀) := restrictionTo q (C.f a)
  let z' (a : C.I₀) := overComp (extendOverHom K (u a)) z
  have hlocal (a : C.I₀) : ∃ x : OverHom (C.f a ≫ q) (structureMap b p (i := i)), universalFamily b p x = z' a := by
    apply affine_existence b p _ (z' a) a.1
    rintro _ ⟨t,rfl⟩
    let t' := extensionProjection K (C.f a ≫ q) t
    have hx := refinedCover_range D hD a ⟨t',rfl⟩
    apply (mem_chartLocus K q z.val a.1.val _).mp hx ((extendOverHom K (u a)).val t)
    exact congrArg (fun h : scalarExtension K (C.f a ≫ q) ⟶ T => h t) (relativeMap_projection K q (C.f a) rfl)
  choose x hx using hlocal
  have compat (a c : C.I₀) : pullback.fst (C.f a) (C.f c) ≫ (x a).val = pullback.snd _ _ ≫ (x c).val := by
    let d := pullback.fst (C.f a) (C.f c) ≫ C.f a ≫ q
    let l : OverHom d (C.f a ≫ q) := ⟨pullback.fst _ _,rfl⟩
    let r : OverHom d (C.f c ≫ q) := ⟨pullback.snd _ _, (pullback.condition_assoc q).symm⟩
    have w : overComp l (u a) = overComp r (u c) := Subtype.ext pullback.condition
    apply congrArg Subtype.val (show overComp l (x a) = overComp r (x c) from universalFamily_injective b p d ?_)
    rw [universalFamily_natural,universalFamily_natural,hx,hx]
    change overComp (extendOverHom K l) (overComp (extendOverHom K (u a)) z) = overComp (extendOverHom K r) (overComp (extendOverHom K (u c)) z)
    have assoc {A B C D S : Scheme.{u}} {a : A ⟶ S} {b : B ⟶ S} {c : C ⟶ S} {d : D ⟶ S}
        (f : OverHom a b) (g : OverHom b c) (h : OverHom c d) : overComp f (overComp g h) = overComp (overComp f g) h := Subtype.ext (Category.assoc ..).symm
    rw [assoc,assoc,← extend_comp,← extend_comp,w]
  let g := C.glueMorphisms (fun a => (x a).val) compat
  have hg (a : C.I₀) : C.f a ≫ g = (x a).val := C.ι_glueMorphisms ..
  let s : OverHom q (structureMap b p (i := i)) := ⟨g,by
    apply C.hom_ext
    intro a
    rw [← Category.assoc,hg,(x a).property]⟩
  refine ⟨s,Subtype.ext (equal_on_extended_cover q C _ _ fun a => ?_)⟩
  have eq : overComp (u a) s = x a := Subtype.ext (hg a)
  exact congrArg Subtype.val ((universalFamily_natural b p (u a) s).symm.trans ((congrArg (universalFamily b p) eq).trans (hx a)))

/-- The projective Weil restriction represents the full functor on k-schemes. -/
def pointsEquiv [Infinite K] : OverHom q (structureMap b p (i := i)) ≃ OverHom (extensionStructure K q) p :=
  Equiv.ofBijective (universalFamily b p) ⟨universalFamily_injective b p q,universalFamily_surjective b p q⟩

end
end ConjectureEGeometry.ProjectiveWeil
