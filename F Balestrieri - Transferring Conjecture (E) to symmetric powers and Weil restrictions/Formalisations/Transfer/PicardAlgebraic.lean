import Transfer.BrauerCyclicPoint

/-! # Geometric vanishing of the cyclic classes used for Lemma 2.1(i)

The obstruction on a cyclic torsor is a coboundary after adjoining a root
of its scalar. The trace of the class therefore lies in the algebraic
Brauer group, even when the torsor does not descend to the base field.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Transfer.CyclicDetection
open SheafLift SheafLift.Cyclic Infinitesimal Brauer ProjectiveWeil WeilEvaluation
open scoped TensorProduct
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] field_etale inverse_left inverse_additive Weil.projection_lfp

variable {k E D Ω : Type} [Field k] [Field E] [Field D] [Field Ω]
  {X Y : Scheme.{0}} {n : ℕ} [NeZero n] {T : X.Etale}
  {i : T ⟶ topTest X} {r : Label n → (T ⟶ T)}
  {a : integers X ⟶ two (multiplicativeGroup X)}

/-- Adjoining a root of the scalar trivialises a cyclic class. -/
theorem vanishes_of_root (t : Torsor i r)
    (p : X ⟶ space E) (q : Eˣ)
    (d : HasDefect (multiplicativeGroup X) r (value a T)
      (fun g h => carry g h • constant p T q))
    (f : Y ⟶ X) [Etale f] (s : Y ⟶ space D) (ι : E →+* D)
    (hf : f ≫ p = s ≫ spec ι)
    (w : Dˣ) (hw : Units.map ι.toMonoidHom q = w ^ n) :
    cohomologicalPullback f 2 (classOf.{0} a) = 0 := by
  let V := (etaleBaseChange f).obj T
  let j : V.left ⟶ T.left := pullback.fst T.hom f
  have hj : j ≫ T.hom = V.hom ≫ f := pullback.condition
  let u := constant s V w
  have e : pull (U := T) (V := V) f (inverseImageUnits f) j hj (constant p T q) =
      n • u := by
    have H := scalar_natural (T.hom ≫ p) (V.hom ≫ s) j ι
      (by rw [← Category.assoc,hj,Category.assoc,hf,Category.assoc]) q.val
    dsimp only [u,constant]
    rw [pull_units]
    let b := Units.map (scalar (V.hom ≫ s)).toMonoidHom
    rw [← show unitSection Y V ((b w) ^ n) = n • unitSection Y V (b w) from
      map_nsmul (sectionsUnits V) n (Additive.ofMul (b w)),← map_pow,← hw]
    exact congrArg (unitSection Y V) (Units.ext H)
  let R (g : Label n) := (etaleBaseChange f).map (r g)
  have D' := d.atPoint f (inverseImageUnits f) j hj R
    (fun g => (etaleBaseChange_square f (r g)).w)
  rw [pull_class,← cohom_value,cohom_vanish]
  apply (t.change f).lift
  rw [res_value]
  apply D'.kill (fun g => digit g • u)
  intro g h
  rw [map_nsmul,map_nsmul,e,show res (multiplicativeGroup Y) (R g) u = u from
    constant_res s w _,← add_smul,← carry_eq,add_smul,
    sub_eq_iff_eq_add,add_comm,mul_smul,smul_comm n]
/-- A root can be obtained at a finite Galois level. -/
theorem root_level [CharZero E] (q : Eˣ) (n : ℕ) [NeZero n] :
    ∃ (L : Level E) (w : Lˣ), Units.map (algebraMap E L).toMonoidHom q = w ^ n := by
  let Ω := AlgebraicClosure E
  haveI : IsGalois E Ω := { }
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E Ω q.val) (NeZero.pos n)
  let L : Level E := FiniteGaloisIntermediateField.adjoin E ({x} : Set Ω)
  let z : L := ⟨x,FiniteGaloisIntermediateField.subset_adjoin E _ (Set.mem_singleton x)⟩
  have e : z ^ n = algebraMap E L q.val := Subtype.ext hx
  have hz : z ≠ 0 := by
    intro h
    rw [h,zero_pow (NeZero.ne n)] at e
    exact (map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap E L).injective
      (mem_nonZeroDivisors_of_ne_zero q.ne_zero)) e.symm
  exact ⟨L,Units.mk0 z hz,Units.ext e.symm⟩

theorem vanishes_algebraically [CharZero E] [IsAlgClosed Ω] (t : Torsor i r)
    (p : X ⟶ space E) (q : Eˣ)
    (d : HasDefect (multiplicativeGroup X) r (value a T)
      (fun g h => carry g h • constant p T q))
    {h : classOf.{0} a ∈ AddCommGroup.torsion _}
    (f : Y ⟶ X) (s : Y ⟶ space Ω) (ι : E →+* Ω)
    (hf : f ≫ p = s ≫ spec ι) :
    brauerPullback f ⟨classOf.{0} a,h⟩ = 0 := by
  letI : Algebra E Ω := ι.toAlgebra
  obtain ⟨L,w,hw⟩ := root_level q n
  let l : L →ₐ[E] Ω := IsAlgClosed.lift
  let b := s ≫ spec l.toRingHom
  have e : f ≫ p = b ≫ fieldExtensionMap L := by
    rw [hf]
    dsimp only [b]
    rw [Category.assoc, spec_over]
    rfl
  let u := pullback.lift f b e
  haveI := base_etale p L
  have H : brauerPullback (extensionProjection L p) ⟨classOf.{0} a,h⟩ = 0 :=
    Subtype.ext (vanishes_of_root t p q d _ (extensionStructure L p) (algebraMap E L)
      pullback.condition w hw)
  rw [← show u ≫ extensionProjection L p = f from pullback.lift_fst ..,
    brauerPullback_comp,AddMonoidHom.comp_apply]
  exact (congrArg (brauerPullback u) H).trans (map_zero _)

variable [Algebra k E] [CharZero k] [CharZero E] [Module.Finite k E]

omit [CharZero E] in
/-- Restriction of Brauer corestriction to a geometric fibre. -/
theorem geometric_trace [Algebra k Ω] [IsAlgClosed Ω] [Fintype (E →ₐ[k] Ω)]
    (p : X ⟶ space k) (b : Brauer (scalarExtension E p)) :
    brauerPullback (extensionProjection Ω p) (finiteFlatBrauerTrace (extensionProjection E p) b) =
      ∑ a : E →ₐ[k] Ω, brauerPullback (Weil.pointAt p a) b := by
  let t := extensionStructure Ω p
  let g := extensionProjection Ω p
  let q := t ≫ fieldExtensionMap (K := k) Ω
  have he : g ≫ p = q := pullback.condition
  let u := relativeMap E p g he
  let v := extensionProjection E q
  let j := ProjectiveWeil.component (k := k) (K := E) Weil.splitEmbeddings t
  have hv (a : E →ₐ[k] Ω) : j a ≫ v = 𝟙 _ := component_projection ..
  haveI (a : E →ₐ[k] Ω) : IsIso (j a ≫ v) := by rw [hv]; infer_instance
  have sq : IsPullback u v (extensionProjection E p) g := Weil.relative_square p q g he
  rw [finiteFlatBrauerTrace_baseChange _ sq,trace_coproduct v j (componentColimit Weil.splitEmbeddings t)]
  apply Finset.sum_congr rfl
  intro a _
  rw [trace_congr _ _ (hv a),trace_id,← AddMonoidHom.comp_apply,← brauerPullback_comp,
    Weil.component_at]

/-- The algebraic Brauer quotient Br₁/Br₀ as a subgroup of Br/Br₀. -/
def algebraicModulo (p : X ⟶ space k) : AddSubgroup (ModuloConstants p) :=
  (brauerPullback (geometricProjection p)).ker.map (modConstants p)

omit [CharZero k] in
theorem algebraic_of_finite (p : X ⟶ space k) [Finite (ModuloConstants p)] :
    Finite (algebraicModulo p) := Finite.of_injective _ Subtype.val_injective

theorem trace_algebraic {p : X ⟶ space k}
    {U : (scalarExtension E p).Etale} {l : U ⟶ topTest _} {R : Label n → (U ⟶ U)}
    (t : Torsor l R) (q : Eˣ)
    {z : integers (scalarExtension E p) ⟶ two (multiplicativeGroup _)}
    (d : HasDefect (multiplicativeGroup _) R (value z U)
      (fun g h => carry g h • constant (extensionStructure E p) U q))
    {h : classOf.{0} z ∈ AddCommGroup.torsion _} :
    modConstants p (finiteFlatBrauerTrace (extensionProjection E p) ⟨classOf.{0} z,h⟩) ∈
      algebraicModulo p := by
  classical
  refine ⟨_,?_,rfl⟩
  change brauerPullback (extensionProjection (AlgebraicClosure k) p)
    (finiteFlatBrauerTrace (extensionProjection E p) ⟨classOf.{0} z,h⟩) = 0
  rw [geometric_trace]
  exact Finset.sum_eq_zero fun a _ => vanishes_algebraically t _ q d _ (geometricStructure p)
    a.toRingHom (Weil.pointAt_structure p a)

variable {F B : Type} [Field F] [Field B] [NumberField E] [NumberField B]
  [Algebra F B] [FiniteDimensional F B] [IsGalois F B]
  {I : Type} [Fintype I]

/-- Infinitude already holds in the algebraic quotient over the base field.
This is the detection argument needed for the hypothesis of Lemma 2.1(i). -/
theorem infinite_algebraic_of_fibres [IsGalois ℚ B] [Algebra ℚ F]
    [IsScalarTower ℚ F B]
    (p : X ⟶ space k) {U : (scalarExtension E p).Etale} {l : U ⟶ topTest _}
    {R : Label n → (U ⟶ U)}
    (x y : space F ⟶ X) (h : x ≫ p = y ≫ p)
    (t : Torsor l R) (hn : 1 < n)
    (ι : I → E →ₐ[ℚ] B) (hi : Function.Injective ι)
    (χ ξ : I → Gal(B/F) →* Label n) (i : I) (g : Gal(B/F))
    (hg : ∀ z, g (ι i z) = ι i z)
    (hc : χ i g = Multiplicative.ofAdd 1) (hz : ξ i g = 1)
    (fx : Fibres (extensionStructure E p) R ι χ x
      (finiteFlatBrauerTrace (extensionProjection E p)))
    (fy : Fibres (extensionStructure E p) R ι ξ y
      (finiteFlatBrauerTrace (extensionProjection E p))) :
    Infinite (algebraicModulo p) := by
  choose a ha hd using fun q : Eˣ =>
    realize t (constant (extensionStructure E p) U q)
      (fun _ => constant_res (extensionStructure E p) q _)
  let w : Eˣ → Brauer (scalarExtension E p) := fun q =>
    ⟨classOf.{0} (a q),(AddCommGroup.mem_torsion _ _).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,NeZero.pos n,ha q⟩)⟩
  let c : Eˣ → algebraicModulo p := fun q =>
    ⟨modConstants p (finiteFlatBrauerTrace (extensionProjection E p) (w q)),
      trace_algebraic t q (hd q)⟩
  let f := (difference_map p x y h).comp (algebraicModulo p).subtype
  let b := fun u => (f (c u)).val
  haveI := infinite_factors hn ι hi χ ξ i g hg hc hz b
    (fun q => defect_div (fx.defect (h := (w q).property) q (hd q))
      (fy.defect (h := (w q).property) q (hd q)))
  refine ⟨fun hfin => ?_⟩
  haveI : Finite (Set.range b) := Set.Finite.to_subtype
    ((Set.finite_range (fun d => (f d).val)).subset (by
      rintro _ ⟨u,rfl⟩
      exact ⟨c u,rfl⟩))
  exact (inferInstance : Infinite (Set.range b)).false

end
end ConjectureE.Transfer.CyclicDetection
