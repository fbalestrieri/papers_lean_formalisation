import ConjectureE.ComparisonTheory.ComparisonEfface

/-! # Complex point evaluation of Kummer roots in the chosen generator -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace Comparison

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement

variable {K L M : Type} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]

variable (p : X ⟶ Spec CField)

open ConjectureE.SheafLift.Boundary LowDegree RootTrace

local notation "μ" => KummerSequence.rootsOfUnity
variable (n : ℕ) [NeZero n]

abbrev primitive := Complex.isPrimitiveRoot_exp n (NeZero.ne n)

def pointLabels : ZMod n ≃+ Sec (μ pt n) top :=
  AddEquiv.ofBijective (labels (𝟙 _) (primitive n) top)
    (by
      haveI : AlgebraicGeometry.IsIntegral top.left :=
        inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec CField))
      exact ⟨labels_injective _ _ _,labels_surjective _ _ _⟩)

def rootValue (x : Pt (U.hom ≫ p)) : Sec (μ X n) U →+ ZMod n :=
  let f := morphism x ≫ U.hom
  (pointLabels n).symm.toAddMonoidHom.comp
    (pull f (inverseImageRoots f n) (V := top)
      (morphism x) (Category.id_comp _).symm)

theorem rootValue_res (a : V ⟶ U) (s : Sec (μ X n) U) (x : Pt (V.hom ≫ p)) :
    rootValue p n x (res _ a s) = rootValue p n (Kummer.change p a x) s := by
  let f : Spec CField ⟶ X := morphism x ≫ V.hom
  have he : (morphism x ≫ a.left) ≫ U.hom = f := by
    rw [Category.assoc,MorphismProperty.Over.w]
  have hw : (morphism x ≫ a.left) ≫ U.hom = top.hom ≫ f :=
    he.trans (Category.id_comp f).symm
  have H := pull_nat f (inverseImageRoots f n)
    (V := top) (morphism x) (Category.id_comp _).symm (morphism x ≫ a.left)
    hw a (𝟙 top) (Category.id_comp _).symm s
  rw [res_id] at H
  refine (congrArg (pointLabels n).symm H).trans ?_
  clear H
  revert hw
  rw [← he]
  intro
  rfl

theorem rootValue_label (g : ZMod n) (x : Pt (U.hom ≫ p)) :
    rootValue p n x (labels p (primitive n) U g) = g := by
  let f : Spec CField ⟶ X := morphism x ≫ U.hom
  have hf : f ≫ p = 𝟙 _ := (Category.assoc ..).trans ((pt_over x).trans sp_id)
  have he := labels_pull (U := U) (W := top) p (primitive n)
    f (morphism x) (Category.id_comp _).symm g
  rw [hf] at he
  exact (congrArg (pointLabels n).symm he).trans ((pointLabels n).symm_apply_apply _)

theorem in_open (a : V ⟶ U) [IsOpenImmersion a.left] (x : Pt (U.hom ≫ p))
    (hx : support x ∈ Set.range a.left) : x ∈ Set.range (Kummer.change p a) := by
  unfold Kummer.change
  rw [overMap_range]
  have hr : Set.range (morphism x) ⊆ Set.range a.left := by
    rintro _ ⟨y,rfl⟩
    rwa [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
  exact ⟨IsOpenImmersion.lift a.left (morphism x) hr,IsOpenImmersion.lift_fac ..⟩

theorem rootValue_regular [Smooth p] (s : Sec (μ X n) U) :
    (fun x => rootValue p n (U := U) x s) ∈ (coeff (U.hom ≫ p) (ZMod n)).sections := by
  intro x
  obtain ⟨V,a,_,_,hx⟩ := Kummer.integral_test p U (support x)
  obtain ⟨g,hg⟩ := labels_surjective p (primitive n) V (res _ a s)
  have he : IsOpenEmbedding (Kummer.change p a) := open_embedding_over _ _
  have H : ∀ᶠ y in 𝓝 x, rootValue p n (U := U) y s = g := by
    filter_upwards [he.isOpen_range.mem_nhds (in_open p a x hx)] with y hy
    obtain ⟨z,rfl⟩ := hy
    rw [← rootValue_res,← hg,rootValue_label]
  filter_upwards [H] with y hy using hy.trans H.self_of_nhds.symm

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
