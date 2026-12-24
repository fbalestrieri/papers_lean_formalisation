import ConjectureE.ProjectiveSpace.TestCoordinates

/-! # Closed immersions and the affine test for cutting by an equation -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hypersurface
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

abbrev sp (f : A →+* B) := Spec.map (CommRingCat.ofHom f)

theorem sp_comp (f : A →+* B) (g : B →+* R) : sp g ≫ sp f = sp (g.comp f) :=
  (Spec.map_comp _ _).symm

theorem sp_inj {f g : A →+* B} (h : sp f = sp g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem sp_surjective (u : Spec (.of B) ⟶ Spec (.of A)) : ∃ f : A →+* B, sp f = u :=
  ⟨(Spec.preimage u).hom,Spec.map_preimage _⟩

def Factors (i : Y ⟶ X) (a : T ⟶ X) : Prop := ∃ b, b ≫ i = a

variable {i : Y ⟶ X} {a : T ⟶ X}

theorem Factors.comp (h : Factors i a) (b : S ⟶ T) : Factors i (b ≫ a) := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨b ≫ c,Category.assoc ..⟩

theorem Factors.range (h : Factors i a) : Set.range a ⊆ Set.range i := by
  obtain ⟨c,rfl⟩ := h
  rintro _ ⟨x,rfl⟩
  exact ⟨c x,rfl⟩

theorem factors_cover [Mono i] (U : T.OpenCover) (h : ∀ t, Factors i (U.f t ≫ a)) :
    Factors i a := by
  unfold Factors at h
  choose b hb using h
  have H (s t) : pullback.fst (U.f s) (U.f t) ≫ b s =
      pullback.snd (U.f s) (U.f t) ≫ b t := by
    rw [← cancel_mono i,Category.assoc,Category.assoc,hb,hb,← Category.assoc,
      pullback.condition,Category.assoc]
  refine ⟨U.glueMorphisms b H,U.hom_ext _ _ fun t => ?_⟩
  rw [← Category.assoc,U.ι_glueMorphisms,hb]

theorem factors_affine [Mono i]
    (h : ∀ (A : CommRingCat.{0}) (b : Spec A ⟶ T), Factors i (b ≫ a)) :
    Factors i a :=
  factors_cover T.affineOpenCover.openCover fun t => h _ (T.affineOpenCover.f t)

theorem factors_square {j : V ⟶ S} {q : V ⟶ Y} {p : S ⟶ X}
    (sq : IsPullback q j i p) (b : T ⟶ S) :
    Factors j b ↔ Factors i (b ≫ p) := by
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c ≫ q,by rw [Category.assoc,sq.w,Category.assoc]⟩
  · rintro ⟨c,hc⟩
    exact ⟨_,sq.lift_snd c b hc⟩

theorem square_of_factors [Mono i] (j : V ⟶ S) [Mono j] (p : S ⟶ X)
    (h : ∀ (A : CommRingCat.{0}) (b : Spec A ⟶ S), Factors j b ↔ Factors i (b ≫ p)) :
    ∃ q, IsPullback q j i p := by
  obtain ⟨q,hq⟩ : Factors i (j ≫ p) := by
    apply factors_affine
    intro A a
    rw [← Category.assoc,← h]
    exact ⟨a,rfl⟩
  refine ⟨q,IsPullback.mk' hq (fun _ _ _ _ e => (cancel_mono j).mp e) ?_⟩
  intro T a b e
  obtain ⟨c,hc⟩ : Factors j b := by
    apply factors_affine
    intro A t
    rw [h,Category.assoc,← e]
    exact ⟨t ≫ a,Category.assoc ..⟩
  exact ⟨c,by rw [← cancel_mono i,Category.assoc,hq,← Category.assoc,hc,e],hc⟩

abbrev eqRing (a : A) := A ⧸ Ideal.span {a}
abbrev proj (a : A) := Ideal.Quotient.mk (Ideal.span {a})
abbrev zeroι (a : A) := sp (proj a)

instance zero_closed (a : A) : IsClosedImmersion (zeroι a) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

theorem proj_zero (a : A) : proj a a = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a))

def descend (a : A) (f : A →+* B) (h : f a = 0) : eqRing a →+* B :=
  Ideal.Quotient.lift _ f fun _ hx => RingHom.mem_ker.mp
    ((Ideal.span_singleton_le_iff_mem (RingHom.ker f)).mpr (RingHom.mem_ker.mpr h) hx)

theorem factors_zero (a : A) (f : A →+* B) :
    Factors (zeroι a) (sp f) ↔ f a = 0 := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨g,rfl⟩ := sp_surjective u
    rw [zeroι,sp_comp] at hu
    rw [← sp_inj hu,RingHom.comp_apply,proj_zero,map_zero]
  · intro h
    exact ⟨sp (descend a f h),sp_comp _ _⟩

/-- The pullback of a closed subscheme along x is defined by a single
specified element a of the test ring, with nilpotents retained. -/
def Equation (i : Y ⟶ X) (x : Spec (.of A) ⟶ X) (a : A) : Prop :=
  ∀ (B : Type) [CommRing B] (f : A →+* B), Factors i (sp f ≫ x) ↔ f a = 0

namespace Equation

variable {x : Spec (.of A) ⟶ X} {r : A}

theorem factors (h : Equation i x r) : Factors i x ↔ r = 0 := by
  have H := h A (RingHom.id A)
  change Factors i (Spec.map (𝟙 (.of A)) ≫ x) ↔ r = 0 at H
  rwa [Spec.map_id,Category.id_comp] at H

theorem restrict (h : Equation i x r) (g : A →+* B) :
    Equation i (sp g ≫ x) (g r) := by
  intro R _ f
  rw [← Category.assoc,sp_comp,h]
  rfl

theorem base_change {p : S ⟶ X} {q : V ⟶ Y} {j : V ⟶ S} (sq : IsPullback q j i p)
    {t : Spec (.of A) ⟶ S} (h : Equation i (t ≫ p) r) : Equation j t r := by
  intro R _ f
  rw [factors_square sq,Category.assoc,h]

theorem square [Mono i] (h : Equation i x r) :
    ∃ q, IsPullback q (zeroι r) i x := by
  apply square_of_factors
  intro B b
  obtain ⟨f,rfl⟩ := sp_surjective b
  rw [factors_zero,h]

theorem of_square {q : Spec (.of (eqRing r)) ⟶ Y}
    (sq : IsPullback q (zeroι r) i x) : Equation i x r := by
  intro B _ f
  rw [← factors_square sq,factors_zero]

theorem range_iff (h : Equation i x r) (z : Spec (.of A)) [Mono i] :
    x z ∈ Set.range i ↔ r ∈ z.asIdeal := by
  obtain ⟨q,sq⟩ := h.square
  have H : x z ∈ Set.range i ↔ z ∈ Set.range (zeroι r) := by
    constructor
    · rintro ⟨y,e⟩
      obtain ⟨t,_,ht⟩ := Scheme.exists_preimage_of_isPullback sq y z e
      exact ⟨t,ht⟩
    · rintro ⟨t,rfl⟩
      exact ⟨q t,congrArg (fun v => v t) sq.w⟩
  rw [H]
  change z ∈ Set.range (PrimeSpectrum.comap (proj r)) ↔ _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker,PrimeSpectrum.mem_zeroLocus,← Ideal.span_le,Ideal.span_eq,
    Ideal.span_singleton_le_iff_mem]

end Equation

end
end ConjectureE.Hypersurface
