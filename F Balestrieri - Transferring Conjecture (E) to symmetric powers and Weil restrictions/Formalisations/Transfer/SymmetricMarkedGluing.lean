import Transfer.SymmetricMarkedInvariants

/-! # Gluing affine product charts along their pairwise intersections -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Transfer.Configuration.Marked
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 2200

variable {X Y S T U V W : Scheme.{0}}

/-- The product of two open charts maps to the global product by an
open immersion whose range is the intersection of the inverse images. -/
theorem product_range {p : X ⟶ S} {q : Y ⟶ S} {r : U ⟶ S} {s : V ⟶ S}
    {a : W ⟶ U} {b : W ⟶ V} (h : IsPullback a b r s)
    (u : U ⟶ X) (v : V ⟶ Y) [IsOpenImmersion u] [IsOpenImmersion v]
    (hu : u ≫ p = r) (hv : v ≫ q = s) (z : W ⟶ pullback p q)
    (ha : z ≫ pullback.fst p q = a ≫ u) (hb : z ≫ pullback.snd p q = b ≫ v) :
    IsOpenImmersion z ∧ Set.range z =
      pullback.fst p q ⁻¹' Set.range u ∩ pullback.snd p q ⁻¹' Set.range v := by
  let f := pullback.map r s p q u v (𝟙 S)
    ((Category.comp_id _).trans hu.symm) ((Category.comp_id _).trans hv.symm)
  have he : z = h.isoPullback.hom ≫ f := by
    apply pullback.hom_ext <;> simp [f,ha,hb,h.isoPullback_hom_fst_assoc,h.isoPullback_hom_snd_assoc]
  rw [he]
  refine ⟨inferInstance,?_⟩
  have hr : Set.range (h.isoPullback.hom ≫ f) = Set.range f := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨h.isoPullback.hom y,rfl⟩
    rintro ⟨y,rfl⟩
    exact ⟨h.isoPullback.inv y,by rw [Scheme.Hom.comp_apply,Scheme.inv_hom_apply]⟩
  exact hr.trans (Scheme.Pullback.range_map ..)

/-- An isomorphism criterion for two schemes covered by the same
charts with compatible restrictions. -/
theorem iso_of_charts {ι : Type} [SemilatticeInf ι] {F : ι → Scheme}
    (f : X ⟶ Y) (g : ∀ i, F i ⟶ X)
    (ext : ∀ a b : X ⟶ X, (∀ i, g i ≫ a = g i ≫ b) → a = b)
    (res : ∀ {i j : ι}, i ≤ j → ∃ t : F i ⟶ F j, t ≫ g j = g i)
    (op : ∀ i, IsOpenImmersion (g i ≫ f))
    (cover : ∀ y : Y, ∃ i, y ∈ Set.range (g i ≫ f))
    (meet : ∀ i j, Set.range (g i ≫ f) ∩ Set.range (g j ≫ f) ⊆ Set.range (g (i ⊓ j) ≫ f)) :
    IsIso f := by
  let C : Y.OpenCover := {
    I₀ := ι, X := F, f := fun i => g i ≫ f
    mem₀ := (Scheme.presieve₀_mem_precoverage_iff _).mpr ⟨cover,op⟩ }
  have agree (i j : C.I₀) :
      pullback.fst (C.f i) (C.f j) ≫ g i = pullback.snd (C.f i) (C.f j) ≫ g j := by
    let a := pullback.fst (C.f i) (C.f j)
    let b := pullback.snd (C.f i) (C.f j)
    let k : ι := (i : ι) ⊓ (j : ι)
    have h : a ≫ C.f i = b ≫ C.f j := pullback.condition
    have hr : Set.range (a ≫ C.f i) ⊆ Set.range (C.f k) := by
      rintro _ ⟨x,rfl⟩
      exact meet i j ⟨⟨a x,rfl⟩,⟨b x,by rw [h]; rfl⟩⟩
    let w := IsOpenImmersion.lift (C.f k) (a ≫ C.f i) hr
    have hw : w ≫ C.f k = a ≫ C.f i := IsOpenImmersion.lift_fac ..
    obtain ⟨l,hl⟩ := res (show k ≤ i from inf_le_left)
    obtain ⟨r,hr'⟩ := res (show k ≤ j from inf_le_right)
    have ha : a = w ≫ l := by
      apply (cancel_mono (C.f i)).mp
      rw [← hw,Category.assoc]
      exact congrArg (w ≫ ·) (by change g k ≫ f = l ≫ g i ≫ f; rw [← Category.assoc,hl])
    have hb : b = w ≫ r := by
      apply (cancel_mono (C.f j)).mp
      rw [← h,← hw,Category.assoc]
      exact congrArg (w ≫ ·) (by change g k ≫ f = r ≫ g j ≫ f; rw [← Category.assoc,hr'])
    change a ≫ g i = b ≫ g j
    rw [ha,hb,Category.assoc,Category.assoc,hl,hr']
  let v := C.glueMorphisms g agree
  have hv (i) : (g i ≫ f) ≫ v = g i := C.ι_glueMorphisms g agree i
  refine ⟨v,ext _ _ (fun i => ?_),C.hom_ext _ _ (fun i => ?_)⟩
  · rw [← Category.assoc,hv,Category.comp_id]
  change (g i ≫ f) ≫ v ≫ f = (g i ≫ f) ≫ 𝟙 Y
  rw [← Category.assoc,hv,Category.comp_id]

end
end ConjectureE.Transfer.Configuration.Marked
