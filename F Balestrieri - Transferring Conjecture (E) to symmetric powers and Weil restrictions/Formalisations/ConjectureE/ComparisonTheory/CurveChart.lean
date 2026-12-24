import ConjectureE.ComparisonTheory.CurveBundle

/-! # Fibres in a product chart -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.BundleLeray

open CategoryTheory TopologicalSpace Topology Filter
open Direct Cohomology Excision Subdivision
open scoped Simplicial

variable {X Y B C : TopCat.{0}} {f : X ⟶ B} {q : Y ⟶ C} {g : Y ⟶ X}
    {h : C ⟶ B} {s : C ⟶ Y} {K : Type} [CommRing K] {n k : ℕ}

variable {F G : TopCat.{0}} {U V W : Set B} {P Q : Set C}

/-- A trivialization of the portion of a fibration over one set. -/
structure Box (f : X ⟶ B) (U : Set B) (F : TopCat.{0}) where
  e : over f U ≃ₜ U × F
  fst : ∀ z, (e z).1.val = f z.val

namespace Box

variable (b : Box f U F)

theorem inv (u : U) (t : F) : f (b.e.symm (u,t)).val = u.val := by
  rw [← b.fst,b.e.apply_symm_apply]

def narrow (i : V ⊆ U) : Box f V F where
  e :=
    { toFun := fun z => (⟨f z.val,z.property⟩,(b.e (embed f i z)).2)
      invFun := fun z => ⟨(b.e.symm (Set.inclusion i z.1,z.2)).val,Eq.mpr
        (congrArg (· ∈ V) (b.inv (Set.inclusion i z.1) z.2)) z.1.property⟩
      left_inv := by
        intro z
        have he : Set.inclusion i (⟨f z.val,z.property⟩ : V) = (b.e (embed f i z)).1 :=
          Subtype.ext (b.fst (embed f i z)).symm
        apply Subtype.ext
        change (b.e.symm (Set.inclusion i (⟨f z.val,z.property⟩ : V),
          (b.e (embed f i z)).2)).val = z.val
        rw [he,Prod.mk.eta,b.e.symm_apply_apply]
        rfl
      right_inv := by
        rintro ⟨v,t⟩
        exact Prod.ext (Subtype.ext (b.inv (Set.inclusion i v) t))
          (congrArg (@Prod.snd U F) (b.e.apply_symm_apply (Set.inclusion i v,t)))
      continuous_toFun := ((f.hom.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
        (b.e.continuous.comp (embed f i).hom.continuous).snd
      continuous_invFun := (b.e.symm.continuous.comp
        (((incl i).hom.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_val.subtype_mk _ }
  fst _ := rfl

variable {x : B} (h : x ∈ U) (hU : ContractibleSpace ↥U)

def back : over f U ⟶ fibre f x :=
  TopCat.ofHom ⟨fun p => ⟨(b.e.symm (⟨x,h⟩,(b.e p).2)).1,b.inv _ _⟩,by
    apply Continuous.subtype_mk
    apply continuous_subtype_val.comp
    exact b.e.continuous_symm.comp (continuous_const.prodMk
      (continuous_snd.comp b.e.continuous))⟩

theorem retraction : atPoint f h ≫ b.back h = 𝟙 (fibre f x) := by
  ext p
  let z := atPoint f h p
  have he : (⟨x,h⟩ : U) = (b.e z).1 := Subtype.ext
    ((show f p.val = x from p.property).symm.trans (b.fst z).symm)
  change (b.e.symm (⟨x,h⟩,(b.e z).2)).1 = z.val
  rw [he,Prod.mk.eta,b.e.symm_apply_apply]

include hU in
theorem deformation : Nonempty (TopCat.Homotopy (b.back h ≫ atPoint f h) (𝟙 (over f U))) := by
  letI := hU
  obtain ⟨_,⟨H⟩⟩ := id_nullhomotopic ↥U
  let H' : (ContinuousMap.const ↥U (⟨x,h⟩ : U)).Homotopy (ContinuousMap.id ↥U) :=
    (H.comp (ContinuousMap.Homotopy.refl (ContinuousMap.const ↥U (⟨x,h⟩ : U)))).trans H.symm
  refine ⟨⟨⟨fun p => b.e.symm (H' (p.1,(b.e p.2).1),(b.e p.2).2),?_⟩,?_,?_⟩⟩
  · fun_prop
  · intro p
    change b.e.symm (H' (0,(b.e p).1),(b.e p).2) = _
    rw [H'.apply_zero]
    rfl
  · intro p
    change b.e.symm (H' (1,(b.e p).1),(b.e p).2) = _
    rw [H'.apply_one,ContinuousMap.id_apply,Prod.mk.eta,b.e.symm_apply_apply]
    rfl

include b hU in
theorem bijective (K : Type) [CommRing K] (n : ℕ) :
    Function.Bijective (restrict (atPoint f h) K n) := by
  obtain ⟨H⟩ := b.deformation h hU
  have he : Function.LeftInverse (restrict (b.back h) K n) (restrict (atPoint f h) K n) := by
    intro z
    rw [← restrict_comp,restrict_homotopy H,restrict_id]
  refine ⟨he.injective,fun z => ⟨restrict (b.back h) K n z,?_⟩⟩
  rw [← restrict_comp,b.retraction,restrict_id]

end Box
end Node.BundleLeray

end
end ConjectureE.GeometricCohomology
