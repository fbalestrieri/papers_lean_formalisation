import ConjectureEGeometry.PrincipalBaseChangeComponentDimension
import Mathlib.Logic.Equiv.PartialEquiv

/-! # The branches of a curve at a scheme point

The spectrum of the local ring is the space of generalizations of the point.
Its minimal primes are therefore the generic points of the irreducible
components through the point. A closed integral component has local kernel
exactly the corresponding prime, including at a singular intersection.
-/

open AlgebraicGeometry CategoryTheory
attribute [local instance] RingHom.ker_isPrime
namespace ConjectureEGeometry.PrincipalBaseChange
noncomputable section
universe u

abbrev ComponentsAt (Z : Scheme.{u}) (y : Z) := {T : irreducibleComponents Z // y ∈ T.val}

private theorem generic_iff_no_generalization {Z : Scheme.{u}} (z : Z) :
    z ∈ genericPoints Z ↔ ∀ w : Z, w ⤳ z → w = z := by
  constructor
  · intro h w hw
    have sub : closure ({z} : Set Z) ⊆ closure {w} :=
      closure_minimal (Set.singleton_subset_iff.mpr hw.mem_closure) isClosed_closure
    have back := h.2 isIrreducible_singleton.closure sub
    exact (hw.antisymm (specializes_iff_mem_closure.mpr (back (subset_closure (Set.mem_singleton w))))).eq
  · intro h
    let T : irreducibleComponents Z := ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
    have e := h _ ((genericPoints.isGenericPoint_ofComponent T).specializes mem_irreducibleComponent)
    exact e ▸ (genericPoints.ofComponent T).property

/-- A stalk prime is minimal exactly when it maps to a generic point of the ambient scheme. -/
theorem minimalPrime_iff_generic_image (Z : Scheme.{u}) (y : Z)
    (P : PrimeSpectrum (Z.presheaf.stalk y)) :
    P.asIdeal ∈ minimalPrimes (Z.presheaf.stalk y) ↔ Z.fromSpecStalk y P ∈ genericPoints Z := by
  rw [← PrimeSpectrum.stableUnderGeneralization_singleton, generic_iff_no_generalization]
  constructor
  · intro h w hw
    have t : Z.fromSpecStalk y P ⤳ y := by
      exact (show Z.fromSpecStalk y P ∈ {z : Z | z ⤳ y} by rw [← Scheme.range_fromSpecStalk]; exact ⟨P, rfl⟩)
    have wMem : w ∈ Set.range (Z.fromSpecStalk y) := by rw [Scheme.range_fromSpecStalk]; exact hw.trans t
    obtain ⟨Q, rfl⟩ := wMem
    have sp : Q ⤳ P := (Z.fromSpecStalk y).isEmbedding.isInducing.specializes_iff.mp hw
    have eq : Q = P := h sp rfl
    rw [eq]
  · intro h P' Q hQP hP
    obtain rfl : P' = P := hP
    exact (Z.fromSpecStalk y).isEmbedding.injective (h _ (hQP.map (Z.fromSpecStalk y).continuous))

/-- The generic point of a specified component through `y`, viewed in
the spectrum of the stalk at `y`. -/
def componentPrimePoint (Z : Scheme.{u}) (y : Z) (T : ComponentsAt Z y) :
    PrimeSpectrum (Z.presheaf.stalk y) := Classical.choose (show
      (genericPoints.ofComponent T.val).val ∈ Set.range (Z.fromSpecStalk y) by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoints.isGenericPoint_ofComponent T.val).specializes T.property)

@[simp] theorem componentPrimePoint_image (Z : Scheme.{u}) (y : Z) (T : ComponentsAt Z y) :
    Z.fromSpecStalk y (componentPrimePoint Z y T) = (genericPoints.ofComponent T.val).val :=
  by
    unfold componentPrimePoint
    exact @Classical.choose_spec _ (fun t => Z.fromSpecStalk y t = (genericPoints.ofComponent T.val).val) _

/-- Components through `y` correspond bijectively to the minimal primes
of its local ring. No noetherian or reduced hypothesis is needed here. -/
def componentAtPrimeEquiv (Z : Scheme.{u}) (y : Z) : ComponentsAt Z y ≃ minimalPrimes (Z.presheaf.stalk y) where
  toFun T := ⟨(componentPrimePoint Z y T).asIdeal, (minimalPrime_iff_generic_image Z y _).mpr
    ((componentPrimePoint_image Z y T).symm ▸ (genericPoints.ofComponent T.val).property)⟩
  invFun P := by
    let p : PrimeSpectrum (Z.presheaf.stalk y) := ⟨P.val, P.property.isPrime⟩
    let t : genericPoints Z := ⟨Z.fromSpecStalk y p, (minimalPrime_iff_generic_image Z y p).mp P.property⟩
    refine ⟨genericPoints.component t, (genericPoints.isGenericPoint t).specializes_iff_mem.mp ?_⟩
    change Z.fromSpecStalk y p ∈ {z : Z | z ⤳ y}
    rw [← Scheme.range_fromSpecStalk]
    exact ⟨p, rfl⟩
  left_inv T := by
    apply Subtype.ext
    apply (genericPoints.equiv (α := Z)).symm.injective
    apply Subtype.ext
    change (genericPoints.ofComponent (genericPoints.component _)).val = _
    rw [genericPoints.ofComponent_component]
    exact componentPrimePoint_image Z y T
  right_inv P := by
    apply Subtype.ext
    let p : PrimeSpectrum (Z.presheaf.stalk y) := ⟨P.val, P.property.isPrime⟩
    let t : genericPoints Z := ⟨Z.fromSpecStalk y p, (minimalPrime_iff_generic_image Z y p).mp P.property⟩
    change (componentPrimePoint Z y ⟨genericPoints.component t, _⟩).asIdeal = p.asIdeal
    apply congrArg PrimeSpectrum.asIdeal
    apply (Z.fromSpecStalk y).isEmbedding.injective
    rw [componentPrimePoint_image]
    change (genericPoints.ofComponent (genericPoints.component _)).val = _
    rw [genericPoints.ofComponent_component]

private theorem fromSpecStalk_bot (D : Scheme.{u}) [IsIntegral D] (z : D) :
    D.fromSpecStalk z (⟨⊥, inferInstance⟩ : PrimeSpectrum (D.presheaf.stalk z)) = genericPoint D := by
  have range : genericPoint D ∈ Set.range (D.fromSpecStalk z) := by
    rw [Scheme.range_fromSpecStalk]
    exact genericPoint_specializes z
  obtain ⟨p, hp⟩ := range
  let b : PrimeSpectrum (D.presheaf.stalk z) := ⟨⊥, inferInstance⟩
  have sp := ((PrimeSpectrum.le_iff_specializes b p).mp (show b.asIdeal ≤ p.asIdeal from bot_le)).map
    (D.fromSpecStalk z).continuous
  rw [hp] at sp
  exact (sp.antisymm (genericPoint_specializes _)).eq

private theorem stalkKernel_image {D Z : Scheme.{u}} [IsIntegral D] (i : D ⟶ Z) (z : D) :
    Z.fromSpecStalk (i z) (⟨RingHom.ker (i.stalkMap z).hom, inferInstance⟩ :
      PrimeSpectrum (Z.presheaf.stalk (i z))) = i (genericPoint D) := by
  let b : PrimeSpectrum (D.presheaf.stalk z) := ⟨⊥, inferInstance⟩
  change (Spec.map (i.stalkMap z) ≫ Z.fromSpecStalk (i z)) b = _
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.Hom.comp_apply, fromSpecStalk_bot]

private theorem generic_component_image {Z : Scheme.{u}} (T : irreducibleComponents Z) :
    componentι T (genericPoint (componentScheme T)) = (genericPoints.ofComponent T).val := by
  apply IsGenericPoint.eq _ (genericPoints.isGenericPoint_ofComponent T)
  have eq := (genericPoint_spec (componentScheme T)).image (componentι T).continuous
  rw [Set.image_univ, show Set.range (componentι T) = T.val from
    ((componentIdeal T).range_subschemeι).trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _),
    (isClosed_of_mem_irreducibleComponents _ T.property).closure_eq] at eq
  exact eq

abbrev componentPoint {Z : Scheme.{u}} {y : Z} (T : ComponentsAt Z y) : componentScheme T.val :=
  ⟨y, T.property⟩

abbrev componentRestriction {Z : Scheme.{u}} {y : Z} (T : ComponentsAt Z y) :
    Z.presheaf.stalk y ⟶ (componentScheme T.val).presheaf.stalk (componentPoint T) :=
  (componentι T.val).stalkMap (componentPoint T)

/-- The bijection takes a geometric component to the kernel of its actual
restriction homomorphism on stalks. -/
theorem componentPrime_eq_kernel {Z : Scheme.{u}} {y : Z} (T : ComponentsAt Z y) :
    (componentAtPrimeEquiv Z y T).val = RingHom.ker (componentRestriction T).hom := by
  let P : PrimeSpectrum (Z.presheaf.stalk y) := ⟨RingHom.ker (componentRestriction T).hom, inferInstance⟩
  change (componentPrimePoint Z y T).asIdeal = P.asIdeal
  apply congrArg PrimeSpectrum.asIdeal
  apply (Z.fromSpecStalk y).isEmbedding.injective
  rw [componentPrimePoint_image]
  exact (stalkKernel_image (componentι T.val) (componentPoint T) |>.trans (generic_component_image T.val)).symm

/-- The local ring on a reduced irreducible component is canonically the
quotient of the ambient stalk by the corresponding minimal prime. -/
def componentStalkEquiv {Z : Scheme.{u}} {y : Z} (T : ComponentsAt Z y) :
    (Z.presheaf.stalk y ⧸ (componentAtPrimeEquiv Z y T).val) ≃+*
      (componentScheme T.val).presheaf.stalk (componentPoint T) :=
  (Ideal.quotEquivOfEq (componentPrime_eq_kernel T)).trans
    (RingHom.quotientKerEquivOfSurjective ((componentι T.val).stalkMap_surjective (componentPoint T)))

@[simp] theorem componentStalkEquiv_mk {Z : Scheme.{u}} {y : Z} (T : ComponentsAt Z y)
    (a : Z.presheaf.stalk y) : componentStalkEquiv T (Ideal.Quotient.mk _ a) = componentRestriction T a := by
  simp [componentStalkEquiv]

private theorem ringLength_equiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  letI : Algebra R S := e.toRingHom.toAlgebra
  exact ((LinearEquiv.ofBijective (Algebra.linearMap R S) e.bijective).length_eq).trans
    (Module.length_eq_of_surjective (M := S) e.surjective)

theorem ord_equiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) (a : R) :
    Ring.ord R a = Ring.ord S (e a) := by
  let I := Ideal.span {a}
  let J := Ideal.span {e a}
  let g : (R ⧸ I) ≃+* (S ⧸ J) := Ideal.quotientEquiv I J e (by simp [I, J, Ideal.map_span])
  exact (Module.length_eq_of_surjective (M := R ⧸ I) Ideal.Quotient.mk_surjective).trans
    ((ringLength_equiv g).trans (Module.length_eq_of_surjective (M := S ⧸ J) Ideal.Quotient.mk_surjective).symm)

/-- The order on the abstract quotient by a minimal prime is the order of
the restricted element on its scheme-theoretic component. -/
theorem ord_component {Z : Scheme.{u}} {y : Z} (T : ComponentsAt Z y) (a : Z.presheaf.stalk y) :
    Ring.ord (Z.presheaf.stalk y ⧸ (componentAtPrimeEquiv Z y T).val) (Ideal.Quotient.mk _ a) =
      Ring.ord ((componentScheme T.val).presheaf.stalk (componentPoint T)) (componentRestriction T a) := by
  simpa only [componentStalkEquiv_mk] using ord_equiv (componentStalkEquiv T) (Ideal.Quotient.mk _ a)

end
end ConjectureEGeometry.PrincipalBaseChange
