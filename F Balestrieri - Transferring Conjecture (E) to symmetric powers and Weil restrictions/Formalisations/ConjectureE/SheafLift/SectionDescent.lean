import ConjectureE.SheafLift.SheafDefect

/-! # Descent of sections and the vanishing of the two-cocycle -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {A : Ab X} {U T : X.Etale}

theorem etale_arrow (i : T ⟶ U) : Etale i.left := by
  haveI : Etale (i.left ≫ U.hom) := by rw [MorphismProperty.Over.w]; exact T.prop
  exact Etale.of_comp _ U.hom

section Cover

variable {ι : Type*} {V : ι → X.Etale} (f : ∀ i, V i ⟶ U)

def Covers : Prop := ∀ x : U.left, ∃ i, x ∈ Set.range (f i).left

theorem covering (h : Covers f) : Sieve.ofArrows V f ∈ X.smallEtaleTopology U := by
  apply (etaleSieve_cover_iff U _).mpr
  intro x
  obtain ⟨i,y,rfl⟩ := h x
  exact ⟨V i,f i,y,(Sieve.mem_ofArrows_iff ..).mpr ⟨i,𝟙 _,(Category.id_comp _).symm⟩,
    etale_arrow _,rfl⟩

abbrev ev (M : AddCommGrpCat.{0}) := AddCommGrpCat.uliftZMultiplesAddEquiv M

theorem ev_map {M N : AddCommGrpCat.{0}} (g : Z ⟶ M) (l : M ⟶ N) :
    ev N (g ≫ l) = l (ev M g) := rfl

theorem eq_cover (h : Covers f) {x y : Sec A U}
    (e : ∀ i, res A (f i) x = res A (f i) y) : x = y := by
  obtain ⟨a,rfl⟩ := (ev _).surjective x
  obtain ⟨b,rfl⟩ := (ev _).surjective y
  apply congrArg (ev _)
  apply A.property.hom_ext_ofArrows f (covering f h)
  exact fun i => (ev _).injective (e i)

theorem glue_cover (h : Covers f) (s : ∀ i, Sec A (V i))
    (e : ∀ ⦃W : X.Etale⦄ ⦃i j⦄ (a : W ⟶ V i) (b : W ⟶ V j),
      a ≫ f i = b ≫ f j → res A a (s i) = res A b (s j)) :
    ∃ x : Sec A U, ∀ i, res A (f i) x = s i := by
  choose t ht using fun i => (ev _).surjective (s i)
  obtain ⟨a,ha,_⟩ := A.property.existsUnique_amalgamation_ofArrows f (covering f h) t (by
    intro W i j a b hab
    apply (ev _).injective
    rw [ev_map,ev_map,ht,ht]
    exact e a b hab)
  exact ⟨ev _ a,fun i => (congrArg (ev _) (ha i)).trans (ht i)⟩

end Cover

theorem eq_locally {x y : Sec A U}
    (h : ∀ p : U.left, ∃ (V : X.Etale) (i : V ⟶ U) (t : V.left), i.left t = p ∧
      res A i x = res A i y) : x = y := by
  choose V i t ht he using h
  exact eq_cover i (fun p => ⟨p,t p,ht p⟩) he

theorem eq_empty [IsEmpty U.left] (x y : Sec A U) : x = y :=
  eq_locally (fun p => isEmptyElim p)

theorem res_injective (A : Ab X) (i : T ⟶ U) [Surjective i.left] :
    Function.Injective (res A i) := by
  intro x y he
  exact eq_locally fun p => ⟨T,i,_,(i.left.surjective p).choose_spec,he⟩

theorem descend (i : T ⟶ U) [Surjective i.left] (s : Sec A T)
    (h : ∀ ⦃V : X.Etale⦄ (a b : V ⟶ T), a ≫ i = b ≫ i → res A a s = res A b s) :
    ∃ x : Sec A U, res A i x = s := by
  obtain ⟨x,hx⟩ := glue_cover (fun _ : Unit => i) (fun p => ⟨(),i.left.surjective p⟩)
    (fun _ => s) (fun _ _ _ a b e => h a b e)
  exact ⟨x,hx ()⟩

variable {G : Type} [Group G] {r : G → (T ⟶ T)} {i : T ⟶ U}

/-- On any common refinement, two maps to the cover differ locally by a
unique group element, with uniqueness tested on nonempty schemes. -/
structure Torsor (i : T ⟶ U) (r : G → (T ⟶ T)) : Prop where
  surj : Surjective i.left
  id : r 1 = 𝟙 T
  mul : ∀ g h, r (g*h) = r g ≫ r h
  over : ∀ g, r g ≫ i = i
  free : ∀ ⦃V : X.Etale⦄, Nonempty V.left → ∀ (a : V ⟶ T) g h, a ≫ r g = a ≫ r h → g = h
  trans : ∀ ⦃V : X.Etale⦄ (a b : V ⟶ T), a ≫ i = b ≫ i → ∀ p : V.left,
    ∃ (W : X.Etale) (j : W ⟶ V) (w : W.left), j.left w = p ∧ ∃ g, j ≫ a ≫ r g = j ≫ b

theorem Torsor.fixed (t : Torsor i r) (s : Sec A T) (h : ∀ g, res A (r g) s = s) :
    ∃ x : Sec A U, res A i x = s := by
  haveI := t.surj
  apply descend
  intro V a b he
  apply eq_locally
  intro p
  obtain ⟨W,j,w,hw,g,hg⟩ := t.trans a b he p
  refine ⟨W,j,w,hw,?_⟩
  rw [res_comp,res_comp,← hg,← Category.assoc,← res_comp A (j ≫ a),h]

theorem Torsor.lift (t : Torsor i r) {z : Sec (two A) U}
    (d : HasDefect A r (res (two A) i z) 0) : Lifts A z := by
  haveI := t.surj
  obtain ⟨y,hy,fixy⟩ := d.invariant t.id t.mul (by
    intro V x g h e a b
    cases isEmpty_or_nonempty V.left with
    | inl he => exact Or.inr (eq_empty _ _)
    | inr ne => exact Or.inl (t.free ne x g h e))
  obtain ⟨x,hx⟩ := t.fixed y fixy
  refine ⟨x,res_injective _ i ?_⟩
  rw [← natural,hx,hy]

theorem Torsor.compare {T : X.Etale} {i : T ⟶ Brauer.topTest X} {r : G → (T ⟶ T)}
    (t : Torsor i r) {a b : integers X ⟶ two A} {c : G → G → Sec A T}
    (ha : HasDefect A r (value a T) c) (hb : HasDefect A r (value b T) c) :
    classOf.{0} a = classOf.{0} b := by
  obtain ⟨x,hx⟩ := t.lift (A := A) (z := value a _ - value b _)
    (by rw [map_sub,res_value,res_value]; exact ha.sub hb)
  exact class_eq_of_lift x hx

end
end ConjectureE.SheafLift
