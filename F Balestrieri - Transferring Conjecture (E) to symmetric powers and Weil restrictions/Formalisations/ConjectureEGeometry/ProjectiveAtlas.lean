import ConjectureEGeometry.CommonAffineChart

/-! # Projective charts and their overlaps for all finite supports

Positive-degree homogeneous principal opens in a projective embedding form a
meet-semilattice. Every overlap is principal inside either chart. Thus passing
to a smaller chart is a single localization of its actual ring of sections.
-/

open AlgebraicGeometry CategoryTheory
namespace ConjectureEGeometry.SymmetricPowerCharts
noncomputable section
universe u
variable {k σ : Type u} [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gr" => MvPolynomial.homogeneousSubmodule σ k
variable {X : Scheme.{u}} (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k))

def IsProjectiveChart (U : X.Opens) : Prop :=
  ∃ (d : ℕ) (_ : 0 < d) (f : gr d), U = i ⁻¹ᵁ Proj.basicOpen gr f.val

abbrev ProjectiveChart := {U : X.Opens // IsProjectiveChart i U}

variable {i}
theorem chart_inf {U V : X.Opens} (hU : IsProjectiveChart i U) (hV : IsProjectiveChart i V) :
    IsProjectiveChart i (U ⊓ V) := by
  obtain ⟨d,hd,f,rfl⟩ := hU
  obtain ⟨e,he,g,rfl⟩ := hV
  exact ⟨d+e, by omega, ⟨f.val*g.val, SetLike.mul_mem_graded f.property g.property⟩,
    by rw [Proj.basicOpen_mul]; rfl⟩

instance : Min (ProjectiveChart i) := ⟨fun U V => ⟨_,chart_inf U.property V.property⟩⟩
instance : SemilatticeInf (ProjectiveChart i) := Subtype.coe_injective.semilatticeInf _ .rfl .rfl (fun _ _ => rfl)

theorem chart_affine [IsClosedImmersion i] (U : ProjectiveChart i) : IsAffineOpen U.val := by
  obtain ⟨d, hd, f, eq⟩ := U.property
  rw [eq]
  exact (Proj.isAffineOpen_basicOpen gr f.val f.property hd).preimage i

/-- A principal open of an affine chart upstairs is principal on its image
under an open immersion. -/
private theorem principal_intersection {Y : Scheme.{u}} {R : CommRingCat.{u}} (j : Spec R ⟶ Y)
    [IsOpenImmersion j] (V : Y.Opens) (a : R) (h : j ⁻¹ᵁ V = PrimeSpectrum.basicOpen a) :
    ∃ b : Γ(Y, j.opensRange), Y.basicOpen b = j.opensRange ⊓ V := by
  rw [← Scheme.Hom.image_top_eq_opensRange]
  refine ⟨(j.appIso ⊤).inv ((Scheme.ΓSpecIso R).inv a), ?_⟩
  rw [← Scheme.image_basicOpen, basicOpen_eq_of_affine, ← h, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Hom.image_top_eq_opensRange]

theorem chart_intersection_principal (U V : ProjectiveChart i) :
    ∃ a : Γ(X,U.val), X.basicOpen a = U.val ⊓ V.val := by
  obtain ⟨d, hd, f, hf⟩ := U.property
  obtain ⟨e, he, g, hg⟩ := V.property
  obtain ⟨b,hb⟩ := principal_intersection (Proj.awayι gr f.val f.property hd)
    (Proj.basicOpen gr g.val) _ (Proj.awayι_preimage_basicOpen gr f.property hd g.property he)
  revert hb b
  rw [Proj.opensRange_awayι]
  intro b hb
  rw [hf, hg]
  exact ⟨i.app _ b, by rw [← Scheme.preimage_basicOpen, hb]; rfl⟩

theorem chart_inclusion_localizes (U V : ProjectiveChart i) [IsClosedImmersion i] (h : U ≤ V) :
    ∃ a : Γ(X,V.val), X.basicOpen a = U.val ∧
      @IsLocalization.Away _ _ a Γ(X,U.val) _ (X.presheaf.map (homOfLE h).op).hom.toAlgebra := by
  obtain ⟨a,ha⟩ := chart_intersection_principal V U
  rw [inf_eq_right.mpr (show U.val ≤ V.val from h)] at ha
  exact ⟨a, ha, (chart_affine V).isLocalization_of_eq_basicOpen a _ ha.symm⟩

theorem exists_chart_for_support [Infinite k] {Y : Scheme.{u}} (p : Y ⟶ X)
    {J : Type*} [Finite J] (z : J → Y) : ∃ U : ProjectiveChart i, ∀ j, p (z j) ∈ U.val := by
  obtain ⟨h,hh⟩ := exists_linear_chart fun j => i (p (z j))
  exact ⟨⟨_, 1, by decide, h, rfl⟩, hh⟩

end
end ConjectureEGeometry.SymmetricPowerCharts
