import ConjectureE.SheafLift.SectionDescent

/-! # Two-cocycles with values in sections of an injective sheaf -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {A : Ab X} {U T : X.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)} {i : T ⟶ U}

theorem Torsor.bases (t : Torsor i r) :
    ∃ (b : ∀ V : X.Etale, (V ⟶ T) → (V ⟶ T)) (s : ∀ V : X.Etale, (V ⟶ T) → G),
      (∀ V x, b V x ≫ r (s V x) = x) ∧ (∀ V x g, b V (x ≫ r g) = b V x) := by
  let S (V : X.Etale) (x : V ⟶ T) := {y : V ⟶ T | ∃ g, y ≫ r g = x}
  have ne (V : X.Etale) (x : V ⟶ T) : (S V x).Nonempty :=
    ⟨x,1,by rw [t.id,Category.comp_id]⟩
  let b (V : X.Etale) (x : V ⟶ T) := (ne V x).choose
  have lift (V : X.Etale) (x : V ⟶ T) : ∃ g, b V x ≫ r g = x := (ne V x).choose_spec
  choose s hs using lift
  refine ⟨b,s,hs,fun V x g => ?_⟩
  have e : S V (x ≫ r g) = S V x := by
    ext y
    constructor
    · rintro ⟨h,hh⟩
      exact ⟨h * g⁻¹,by rw [t.mul,← Category.assoc,hh,Category.assoc,← t.mul,mul_inv_cancel,
        t.id,Category.comp_id]⟩
    rintro ⟨h,hh⟩
    exact ⟨h*g,by rw [t.mul,← Category.assoc,hh]⟩
  exact congrArg (fun s : {s : Set (V ⟶ T) // s.Nonempty} => s.property.choose)
    (show (⟨_,ne V (x ≫ r g)⟩ : {s : Set (V ⟶ T) // s.Nonempty}) = ⟨_,ne V x⟩ from Subtype.ext e)

abbrev edges (T : X.Etale) (S : Type) : X.Etaleᵒᵖ ⥤ Type where
  obj V := (V.unop ⟶ T) × S
  map f := ↾fun x => (f.unop ≫ x.1,x.2)
  map_id _ := by ext x <;> simp
  map_comp _ _ := by ext x <;> simp

abbrev freeEdges (T : X.Etale) (S : Type) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{0} :=
  edges T S ⋙ AddCommGrpCat.free

theorem Torsor.solve_one (t : Torsor i r) [Injective A] (z : G → Sec A T)
    (hz : ∀ g h, z (g*h) = z g + res A (r g) (z h)) :
    ∃ b : Sec A T, ∀ g, res A (r g) b - b = z g := by
  haveI := injective_underlying A
  apply solve (I := A.obj) r t.id t.mul z hz
  intro V x g h e
  cases isEmpty_or_nonempty V.left with
  | inl he => exact eq_empty _ _
  | inr ne => rw [t.free ne x g h e]

theorem Torsor.solve_two (t : Torsor i r) [Injective A] (c : G → G → Sec A T)
    (hc : ∀ g h l, res A (r g) (c h l) + c g (h*l) = c g h + c (g*h) l) :
    ∃ b : G → Sec A T, ∀ g h, b g + res A (r g) (b h) - b (g*h) = c g h := by
  obtain ⟨b,s,hs,hb⟩ := t.bases
  let a (V : X.Etale) (x : V ⟶ T) (g : G) := res A (b V x) (c (s V x) g)
  have delta (V : X.Etale) (x : V ⟶ T) (g h : G) :
      a V x g + a V (x ≫ r g) h - a V x (g*h) = res A x (c g h) := by
    cases isEmpty_or_nonempty V.left with
    | inl he => exact eq_empty _ _
    | inr ne =>
      have e : s V (x ≫ r g) = s V x * g := by
        apply t.free ne (b V x)
        have hh := hs V (x ≫ r g)
        rw [hb] at hh
        rw [hh,t.mul,← Category.assoc,hs]
      unfold a
      rw [hb,e,← map_add,← hc,map_add,res_comp,hs,add_sub_cancel_right]
  haveI := injective_underlying A
  let m (V : X.Etaleᵒᵖ) : (freeEdges T G).obj V →+ A.obj.obj V :=
    FreeAbelianGroup.lift fun x : (V.unop ⟶ T) × G => a V.unop x.1 x.2
  have hm (V : X.Etale) (x : V ⟶ T) (g : G) :
      m (op V) (FreeAbelianGroup.of (x,g)) = a V x g :=
    FreeAbelianGroup.lift_apply_of _ _
  obtain ⟨d,hd⟩ := natural_extension (P := freeEdges T G) (I := A.obj) m
  let q (g : G) := d.app (op T) (FreeAbelianGroup.of (𝟙 T,g))
  have he (V : X.Etale) (x : V ⟶ T) (g : G) :
      res A x (q g) = d.app (op V) (FreeAbelianGroup.of (x,g)) := by
    change A.obj.map x.op (d.app (op T) _) = _
    rw [← NatTrans.naturality_apply]
    have eq : (freeEdges T G).map x.op (FreeAbelianGroup.of (𝟙 T,g)) =
        FreeAbelianGroup.of (x,g) := by
      change FreeAbelianGroup.map (fun v : (T ⟶ T) × G => (x ≫ v.1,v.2)) _ = _
      rw [free_map,Category.comp_id]
    rw [eq]
  refine ⟨q,fun g h => ?_⟩
  rw [he]
  unfold q
  rw [← map_add,← map_sub,hd]
  · have H := delta T (𝟙 T) g h
    rw [Category.id_comp,res_id] at H
    rw [map_sub,map_add,hm,hm,hm]
    exact H
  intro V f
  change FreeAbelianGroup.lift (fun x : (V.unop ⟶ T) × G => a V.unop x.1 x.2)
      (FreeAbelianGroup.map (fun v : (T ⟶ T) × G => (f.unop ≫ v.1,v.2)) _) = _
  simp only [map_sub,map_add,free_map,FreeAbelianGroup.lift_apply_of,Category.comp_id,hm]
  have H := delta T (𝟙 T) g h
  rw [Category.id_comp,res_id] at H
  rw [delta]
  simpa only [map_sub,map_add] using congrArg (res A f.unop) H.symm

end
end ConjectureE.SheafLift
