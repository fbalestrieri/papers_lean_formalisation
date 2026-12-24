import ConjectureE.GeometricCohomology.GraphClosure

/-! # The schematic generic point in every ratio chart -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "G" => projGrading k n
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {g : MvPolynomial (Fin (n+1)) k}

variable {i : D ⟶ X} {E : Type} [Field E]
variable [Infinite k] [IsClosedImmersion i] [IsAffineHom j] [IsClosedImmersion u]
    [hp : SmoothOfRelativeDimension (m+r+1) p]
    [hs : SmoothOfRelativeDimension m (i ≫ p)]

include hp hs in
theorem Ratios.nonempty_domain [Nonempty D]
    (H : Ratios u j g F) (hj : j ≫ projectiveStructure k n = p)
    (hi : ZeroScheme i j p (Fin.cons g F))
    (hg : g.IsHomogeneous d) (hF : ∀ l, (F l).IsHomogeneous d) (hd : 0 < d) :
    (domain j g : Set X).Nonempty := by
  obtain ⟨b,_,_⟩ := H.exceptional hi
  obtain ⟨x⟩ := ‹Nonempty D›
  haveI : Nonempty Z := ⟨b (graph (i ≫ p) (0 : Fin r → k) x)⟩
  obtain ⟨z,hz⟩ := (H.graph_dense (m := m) hj hi hg hF hd).nonempty
  exact ⟨ambient u z,not_not.mp (mt (mem_locus _ _).mpr hz)⟩

include hp hs in
theorem Ratios.generic_lift [Nonempty D] [IsIntegral X]
    (H : Ratios u j g F) (hj : j ≫ projectiveStructure k n = p)
    (hi : ZeroScheme i j p (Fin.cons g F))
    (hg : g.IsHomogeneous d) (hF : ∀ l, (F l).IsHomogeneous d) (hd : 0 < d)
    (η : Spec (.of E) ⟶ X) [IsDominant η] :
    ∃ a : Spec (.of E) ⟶ Z, IsSchemeTheoreticallyDominant a ∧
        a ≫ ambient u = η ∧ Set.range η ⊆ domain j g := by
  let U := domain j g
  obtain ⟨w,sq⟩ := H.graph_section hj hd hg
  haveI := H.graph_dominant (m := m) hj hi hg hF hd sq
  have hη : Dense (Set.range η) := η.denseRange
  obtain ⟨x,hx,⟨t,ht⟩⟩ := hη.inter_open_nonempty _ U.isOpen
    (H.nonempty_domain (m := m) hj hi hg hF hd)
  have he : Set.range η ⊆ U := by
    rintro _ ⟨t',rfl⟩
    rwa [Subsingleton.elim t' t,ht]
  let a := IsOpenImmersion.lift U.ι η (by rw [Scheme.Opens.range_ι]; exact he)
  have ha : a ≫ U.ι = η := IsOpenImmersion.lift_fac ..
  haveI : IsDominant (a ≫ U.ι) := by rw [ha]; infer_instance
  haveI := IsDominant.of_comp_of_isOpenImmersion a U.ι
  haveI : IsSchemeTheoreticallyDominant a := IsSchemeTheoreticallyDominant.of_isDominant a
  exact ⟨a ≫ w,inferInstance,by rw [Category.assoc,sq.w,Category.id_comp]; exact ha,he⟩

include hp hs in
theorem Ratios.generic_coordinates [Nonempty D] [IsIntegral X]
    (H : Ratios u j g F) (hj : j ≫ projectiveStructure k n = p)
    (hi : ZeroScheme i j p (Fin.cons g F))
    (hg : g.IsHomogeneous d) (hF : ∀ l, (F l).IsHomogeneous d) (hd : 0 < d)
    {η : Spec (.of E) ⟶ X} [IsDominant η]
    {c : k →+* E} {v : Fin (n+1) → E} {l : Fin (n+1)} {h : v l = 1}
    (hc : η ≫ j = affinePoint c v l h) (hη : η ≫ p = sp c) :
    eval₂Hom c v g ≠ 0 ∧
      ∃ a : Spec (.of E) ⟶ Z, IsSchemeTheoreticallyDominant a ∧
        a ≫ ambient u = η ∧ a ≫ projection u =
          sp (eval₂Hom c (fun t => eval₂Hom c v (F t) / eval₂Hom c v g)) := by
  obtain ⟨a,ha,he,hu⟩ := H.generic_lift (m := m) hj hi hg hF hd η
  have hn : eval₂Hom c v g ≠ 0 := by
    have hm : IsLocalRing.closedPoint E ∈ (η ≫ j) ⁻¹ᵁ Proj.basicOpen G g :=
      hu (Set.mem_range_self _)
    rw [hc,affinePoint_homogeneous c v l h hd hg] at hm
    exact fun e => hm (e.symm ▸ (IsLocalRing.closedPoint E).asIdeal.zero_mem)
  refine ⟨hn,a,ha,he,?_⟩
  obtain ⟨b,hb⟩ := sp_surjective (a ≫ projection u)
  have he' : b.comp C = c := by
    apply sp_inj
    rw [← scalar_over,hb,Category.assoc,← ambient_over,← Category.assoc,he,hη]
  have hm := H.on_member a hb.symm (by rw [← Category.assoc,he,hc])
  rw [he'] at hm
  rw [← hb]
  apply congrArg sp
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [eval₂Hom_C]
    exact DFunLike.congr_fun he' x
  · intro t
    simp only [eval₂Hom_X',hm,mul_div_cancel_right₀ _ hn]

end
end ConjectureE.GeometricCohomology
