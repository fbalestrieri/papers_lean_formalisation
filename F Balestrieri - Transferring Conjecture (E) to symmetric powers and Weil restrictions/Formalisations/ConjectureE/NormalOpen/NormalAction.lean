import ConjectureE.NormalOpen.GenericNormalization

/-! # The Galois action on normalized charts and their refinements -/

open scoped nonZeroDivisors
namespace ConjectureE.NormalOpen
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] {F L M : Type} [Field F] [Field L] [Field M]
    [Algebra R F] [Algebra F L] [Algebra F M] [Algebra R L] [Algebra R M]
    [IsScalarTower R F L] [IsScalarTower R F M] {r s : R}

def refineMap (φ : L →ₐ[F] M) (h : r ∣ s) : chart L r →ₐ[R] chart M s :=
  ((φ.restrictScalars R).comp (chart L r).val).codRestrict _ (fun x => by
    obtain ⟨n,hn⟩ := x.property
    apply mem_mono M r h
    refine ⟨n,?_⟩
    have e := hn.map (φ.restrictScalars R)
    rw [map_mul,map_pow,AlgHom.commutes] at e
    exact e)

abbrev act (r : R) (g : Gal(L/F)) : chart L r →ₐ[R] chart L r :=
  refineMap g.toAlgHom (dvd_refl _)

theorem act_one (r : R) : act r (1 : Gal(L/F)) = AlgHom.id _ _ :=
  AlgHom.ext fun _ => Subtype.ext rfl

theorem act_mul (r : R) (g t : Gal(L/F)) : act r (g*t) = (act r g).comp (act r t) :=
  AlgHom.ext fun _ => Subtype.ext rfl

theorem act_comm (φ : L →ₐ[F] M) (h : r ∣ s) (g : Gal(L/F)) (t : Gal(M/F))
    (e : ∀ x, φ (g x) = t (φ x)) :
    (refineMap φ h).comp (act r g) = (act s t).comp (refineMap φ h) :=
  AlgHom.ext fun x => Subtype.ext (e x)

theorem subalgebra_generators {A : Type} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (φ : A →ₐ[R] L) :
    ∃ S : Set L, S.Finite ∧ ∀ T : Subalgebra R L, S ⊆ T → ∀ x, φ x ∈ T := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  refine ⟨φ '' (s : Set A),s.finite_toSet.image _,fun T h x => ?_⟩
  have he : ⊤ ≤ T.comap φ := by
    rw [← hs]
    exact Algebra.adjoin_le (fun y hy => h ⟨y,hy,rfl⟩)
  exact he (show x ∈ (⊤ : Subalgebra R A) from trivial)

variable [IsDomain R] [IsFractionRing R F] [FiniteDimensional F L]

include F in
theorem chart_algebraic (L : Type) [Field L] [Algebra R L] [Algebra F L]
    [IsScalarTower R F L] [FiniteDimensional F L] (r : R) :
    Algebra.IsAlgebraic R (chart L r) := by
  haveI := algebraic (R := R) F L
  exact ⟨fun _ => (isAlgebraic_algHom_iff (chart L r).val Subtype.val_injective).mp (Algebra.IsAlgebraic.isAlgebraic _)⟩

theorem act_injective (r : R) : Function.Injective (act (F := F) (L := L) r) := by
  haveI := algebraic (R := R) F L
  haveI := faithful (R := R) F L
  haveI := fractions L r
  intro g h e
  apply AlgEquiv.ext
  intro x
  have eq (z : chart L r) : g (algebraMap (chart L r) L z) = h (algebraMap (chart L r) L z) :=
    congrArg (fun f : chart L r →ₐ[R] chart L r => (f z).val) e
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (chart L r) x
  rw [map_div₀,map_div₀,eq,eq]

variable [IsIntegrallyClosed R] [IsNoetherianRing R] [Algebra.IsSeparable F L]

include F in
theorem prepare_map {A : Type} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (φ : A →ₐ[R] L) (S : Set L) (hS : S.Finite) :
    ∃ a : R, a ≠ 0 ∧ ∀ r : R, r ≠ 0 → a ∣ r →
      Algebra.Etale R (chart L r) ∧ S ⊆ chart L r ∧
        ∃ f : A →ₐ[R] chart L r, ∀ x, (f x).val = φ x := by
  obtain ⟨t,ht,he⟩ := subalgebra_generators φ
  obtain ⟨a,ha,h⟩ := prepare (R := R) F L (S ∪ t) (hS.union ht)
  refine ⟨a,ha,fun r hr hd => ?_⟩
  obtain ⟨et,sub⟩ := h r hr hd
  exact ⟨et,Set.subset_union_left.trans sub,φ.codRestrict _ (he _ <|
    Set.subset_union_right.trans sub),fun _ => rfl⟩

end
end ConjectureE.NormalOpen
