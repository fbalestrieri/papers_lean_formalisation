import ConjectureE.Hypersurface.SmoothCoordinate

/-! # Smoothness of a specified relative dimension around a fibre -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Hypersurface
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open SmoothDimension
variable {n : ℕ}

def DimAt (n : ℕ) (p : X ⟶ S) (x : X) : Prop :=
  ∃ (V : Scheme.{0}) (i : V ⟶ X), IsOpenImmersion i ∧ x ∈ Set.range i ∧
    SmoothOfRelativeDimension n (i ≫ p)

theorem dimAt_iff (p : X ⟶ S) :
    SmoothOfRelativeDimension n p ↔ ∀ x, DimAt n p x := by
  refine ⟨fun h x => ⟨_,𝟙 X,inferInstance,⟨x,rfl⟩,by rwa [Category.id_comp]⟩,
    source_local (@SmoothOfRelativeDimension n) p⟩

theorem dimAt_open (p : X ⟶ S) : IsOpen {x | DimAt n p x} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨V,i,hi,hx,h⟩
  exact ⟨_,fun _ hy => ⟨V,i,hi,hy,h⟩,i.isOpenEmbedding.isOpen_range,hx⟩

theorem DimAt.pull {v : Y ⟶ X} {q : Y ⟶ T} {p : X ⟶ S} {g : T ⟶ S}
    (sq : IsPullback v q p g) {y : Y} (h : DimAt n p (v y)) : DimAt n q y := by
  obtain ⟨W,i,hi,⟨w,hw⟩,H⟩ := h
  have P := IsPullback.of_hasPullback i v
  obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback P w y hw
  exact ⟨_,_,inferInstance,⟨z,hz⟩,dimension_on_pullback (P.paste_vert sq) H⟩

theorem DimAt.descend_open {v : Y ⟶ X} [IsOpenImmersion v] {p : X ⟶ S}
    {y : Y} (h : DimAt n (v ≫ p) y) : DimAt n p (v y) := by
  obtain ⟨W,i,hi,⟨w,rfl⟩,H⟩ := h
  exact ⟨_,i ≫ v,inferInstance,⟨w,rfl⟩,by rwa [Category.assoc]⟩

theorem smooth_shrink (p : X ⟶ Spec (.of R)) [IsProper p] (x : Spec (.of R))
    (h : ∀ y, p y = x → DimAt n p y) :
    ∃ r : R, r ∉ x.asIdeal ∧
      ∀ {Y T : Scheme.{0}} {q : Y ⟶ T} {v : Y ⟶ X} {g : T ⟶ Spec (.of R)},
        IsPullback v q p g → (∀ t, g t ∈ PrimeSpectrum.basicOpen r) →
        SmoothOfRelativeDimension n q := by
  let U := {a | DimAt n p a}
  have ho : IsOpen (p '' Uᶜ)ᶜ := (p.isClosedMap _ (dimAt_open p).isClosed_compl).isOpen_compl
  have hx : x ∈ (p '' Uᶜ)ᶜ := by
    rintro ⟨y,hy,e⟩
    exact hy (h y e)
  obtain ⟨_,⟨_,⟨r,rfl⟩,rfl⟩,hr,sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx ho
  refine ⟨r,hr,?_⟩
  intro Y T q v g sq hg
  rw [dimAt_iff]
  intro y
  apply DimAt.pull sq
  by_contra hn
  exact sub (hg (q y)) ⟨v y,hn,congrArg (fun m => m y) sq.w⟩

theorem equation_dimAt {x : Spec (.of A) ⟶ X} [IsOpenImmersion x]
    {u : Y ⟶ X} [Mono u] {p : X ⟶ Spec (.of R)} [hd : SmoothOfRelativeDimension (n+1) p]
    {c : R →+* A} {f : A} (hc : x ≫ p = sp c) (h : Equation u x f)
    {z : Spec (.of A)} (ht : Transverse c f z) {y : Y} (hy : u y = x z) :
    DimAt n (u ≫ p) y := by
  have HD := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (n+1)) hd x
  rw [hc] at HD
  obtain ⟨B,g,hg,⟨w,rfl⟩,H⟩ := transverse_local ht HD
  obtain ⟨b,sq⟩ := (h.restrict g).square
  haveI : IsOpenImmersion b :=
    MorphismProperty.of_isPullback sq.flip (inferInstanceAs (IsOpenImmersion (sp g ≫ x)))
  obtain ⟨t,ht,_⟩ := Scheme.exists_preimage_of_isPullback sq y w hy
  refine ⟨_,b,inferInstance,⟨t,ht⟩,?_⟩
  rw [← Category.assoc,sq.w,Category.assoc,Category.assoc,hc,sp_comp]
  exact H

end
end ConjectureE.Hypersurface
