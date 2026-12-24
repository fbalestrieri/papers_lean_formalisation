import ConjectureEGeometry.EtaleBrauer
import ConjectureEGeometry.EtaleCharts

/-! # The local surjectivity in the étale Kummer sequence

For an invertible integer `n`, the quotient by `X^n-u` is a finite étale
surjective cover. The class of `X` is a unit with `n`th power equal to the
pullback of `u`. This construction applies over arbitrary residue characteristics
in which `n` is invertible, including nonreduced base rings.
-/
open CategoryTheory AlgebraicGeometry Polynomial
namespace ConjectureEGeometry.KummerCover
noncomputable section
universe v
variable {R : Type v} [CommRing R] [Nontrivial R]

abbrev equation (n : ℕ) (u : Rˣ) : R[X] := X ^ n - C u.val

private theorem degree_nonzero (n : ℕ) (hn : IsUnit (n : R)) : n ≠ 0 := by
  rintro rfl
  exact zero_ne_one (by simpa only [Nat.cast_zero, isUnit_zero_iff] using hn)

omit [Nontrivial R] in
theorem root_power (n : ℕ) (u : Rˣ) :
    AdjoinRoot.root (equation n u) ^ n = algebraMap R (AdjoinRoot (equation n u)) u.val := by
  apply sub_eq_zero.mp
  simpa only [equation, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq] using AdjoinRoot.mk_self (f := equation n u)

/-- The unit is represented by the residue class of `X`. -/
def unitRoot (n : ℕ) (hn : IsUnit (n : R)) (u : Rˣ) : (AdjoinRoot (equation n u))ˣ :=
  ((isUnit_pow_iff (degree_nonzero n hn)).mp <| (root_power n u) ▸ u.isUnit.map (algebraMap R _)).unit

@[simp] theorem unitRoot_val (n : ℕ) (hn : IsUnit (n : R)) (u : Rˣ) :
    (unitRoot n hn u).val = AdjoinRoot.root (equation n u) := IsUnit.unit_spec _

@[simp] theorem unitRoot_power (n : ℕ) (hn : IsUnit (n : R)) (u : Rˣ) :
    unitRoot n hn u ^ n = Units.map (algebraMap R (AdjoinRoot (equation n u))) u := by
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val, unitRoot_val, Units.coe_map] using root_power n u

/-- The projection of the explicit affine quotient is finite, étale and surjective. -/
theorem finite_etale_surjective (n : ℕ) (hn : IsUnit (n : R)) (u : Rˣ) :
    IsFinite (AffineCover.projection (equation n u)) ∧ Etale (AffineCover.projection (equation n u)) ∧
      Surjective (AffineCover.projection (equation n u)) := by
  have deg := degree_nonzero n hn
  have monic := monic_X_pow_sub_C u.val deg
  have geom := AffineCover.finite_flat_surjective (equation n u) monic (by simpa [equation] using Nat.pos_of_ne_zero deg)
  refine ⟨geom.1, EtaleCharts.etale_of_derivative_unit monic ?_, geom.2.2⟩
  have unit := (unitRoot n hn u).isUnit
  rw [unitRoot_val] at unit
  simpa only [equation, derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul,
    map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq] using
    (hn.map (algebraMap R (AdjoinRoot (equation n u)))).mul (unit.pow (n-1))

/-- Pullback along `S → Spec Γ(S)` supplies a single finite étale covering of
an arbitrary scheme on which the given global unit has an `n`th root. -/
theorem exists_cover_with_unit_root (S : Scheme.{v}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) (u : Γ(S, ⊤)ˣ) :
    ∃ (Y : Scheme.{v}) (f : Y ⟶ S), IsFinite f ∧ Etale f ∧ Surjective f ∧
      ∃ w : Γ(Y, ⊤)ˣ, w ^ n = Units.map f.appTop.hom u := by
  cases subsingleton_or_nontrivial Γ(S, ⊤) with
  | inl h =>
    exact ⟨S, 𝟙 S, inferInstance, inferInstance, inferInstance, 1, Subsingleton.elim _ _⟩
  | inr h =>
    let A := AdjoinRoot (equation n u)
    let r : Γ(S, ⊤) ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap _ A)
    let g := AffineCover.projection (equation n u)
    obtain ⟨hfin, heta, hsurj⟩ := finite_etale_surjective n hn u
    letI : IsFinite g := hfin
    letI : Etale g := heta
    letI : Surjective g := hsurj
    let Y := Limits.pullback S.toSpecΓ g
    let f : Y ⟶ S := Limits.pullback.fst S.toSpecΓ g
    let b : Y ⟶ Spec (.of A) := Limits.pullback.snd S.toSpecΓ g
    let φ : CommRingCat.of A ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso (.of A)).inv ≫ b.appTop
    have nat : r ≫ (Scheme.ΓSpecIso (.of A)).inv = (Scheme.ΓSpecIso Γ(S, ⊤)).inv ≫ g.appTop := by
      apply (cancel_mono (Scheme.ΓSpecIso (.of A)).hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [show g = Spec.map r from rfl, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    have base : r ≫ φ = f.appTop := by
      rw [show φ = (Scheme.ΓSpecIso (.of A)).inv ≫ b.appTop from rfl, ← Category.assoc, nat, Category.assoc,
        ← Scheme.Hom.comp_appTop, ← Limits.pullback.condition, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
        Iso.inv_hom_id_assoc]
    refine ⟨Y, f, inferInstanceAs (IsFinite (Limits.pullback.fst _ g)),
      inferInstanceAs (Etale (Limits.pullback.fst _ g)), inferInstanceAs (Surjective (Limits.pullback.fst _ g)),
      Units.map φ.hom (unitRoot n hn u), ?_⟩
    rw [← map_pow, unitRoot_power]
    exact congrArg (fun ψ : Γ(S, ⊤) ⟶ Γ(Y, ⊤) => Units.map ψ.hom.toMonoidHom u) base

/-- On the small étale site the `n`th-power endomorphism of the presheaf of
units is locally surjective in mathlib's sense. -/
theorem locallySurjective_unitsPresheaf (S : Scheme.{v}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    Presheaf.IsLocallySurjective S.smallEtaleTopology (n • 𝟙 (EtaleBrauer.unitsPresheaf S)) where
  imageSieve_mem {U} u := by
    change Presheaf.imageSieve _ _ ∈ S.smallGrothendieckTopology @Etale U
    rw [Scheme.mem_smallGrothendieckTopology]
    have hU : IsUnit (n : Γ(U.left, ⊤)) := by
      let pull : Γ(S, ⊤) →+* Γ(U.left, ⊤) := U.hom.appTop.hom
      exact (map_natCast pull n) ▸ hn.map pull
    obtain ⟨Y, f, _, heta, hsurj, w, hw⟩ := exists_cover_with_unit_root U.left n hU u.toMul
    let 𝒰 : Scheme.Cover.{v} (Scheme.precoverage @Etale) U.left := f.cover heta
    let _ (i : 𝒰.I₀) : (𝒰.X i).Over S := ⟨𝒰.f i ≫ U.hom⟩
    let _ : 𝒰.Over S := { isOver_map _ := ⟨rfl⟩ }
    refine ⟨𝒰, inferInstance, fun i => MorphismProperty.comp_mem _ _ _ (𝒰.map_prop i) U.prop, ?_⟩
    rintro _ _ ⟨i⟩
    exact ⟨Additive.ofMul w, congrArg Additive.ofMul hw⟩

end
end ConjectureEGeometry.KummerCover
