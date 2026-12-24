import ConjectureEGeometry.ChowRamifiedPullback

/-! # Local rings of scheme-theoretic fibres

For any morphism and any source point, the local ring in the geometric
construction of its residue fibre is the quotient of the original local
ring by the maximal ideal from the base. This identifies the weights in
the ramified divisor formula with lengths on the actual fibre.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
namespace ConjectureEGeometry.FlatCurvePullback
noncomputable section
universe u

private def pointedStalkMap {V W : Scheme.{u}} (i : V ⟶ W) (v : V) (w : W) (e : i v = w) :
    W.presheaf.stalk w ⟶ V.presheaf.stalk v := e ▸ i.stalkMap v

private theorem pointedStalkMap_spec {V W : Scheme.{u}} (i : V ⟶ W) (v : V) (w : W) (e : i v = w) :
    Spec.map (pointedStalkMap i v w e) ≫ W.fromSpecStalk w = V.fromSpecStalk v ≫ i := by
  subst w
  exact Scheme.SpecMap_stalkMap_fromSpecStalk i

private theorem localFactor {V : Scheme.{u}} {A : CommRingCat.{u}} [IsLocalRing A]
    (g : Spec A ⟶ V) (v : V) (e : g (closedPoint A) = v) :
    ∃ h : V.presheaf.stalk v ⟶ A, Spec.map h ≫ V.fromSpecStalk v = g := by
  subst v
  exact ⟨Scheme.stalkClosedPointTo g, Scheme.Spec_stalkClosedPointTo_fromSpecStalk g⟩

private theorem ext_fromSpecStalk {V : Scheme.{u}} (v : V) {A : CommRingCat.{u}}
    (g h : V.presheaf.stalk v ⟶ A)
    (e : Spec.map g ≫ V.fromSpecStalk v = Spec.map h ≫ V.fromSpecStalk v) : g = h :=
  Spec.map_injective ((cancel_mono _).mp e)

/-- The ring of the fibre at the chosen point as a quotient of the source stalk. -/
def fibreStalkEquiv {X Y : Scheme.{u}} (f : Y ⟶ X) (y : Y) :
    (Y.presheaf.stalk y ⧸ localFibreIdeal f y) ≃+*
      (f.fiber (f y)).presheaf.stalk (f.asFiber y) := by
  let R := X.presheaf.stalk (f y)
  let S := Y.presheaf.stalk y
  let J := localFibreIdeal f y
  let P := f.fiber (f y)
  let z := f.asFiber y
  let i := f.fiberι (f y)
  let j := f.fiberToSpecResidueField (f y)
  let b := pointedStalkMap i z y (f.fiberι_asFiber y)
  have bs : Spec.map b ≫ Y.fromSpecStalk y = P.fromSpecStalk z ≫ i := pointedStalkMap_spec ..
  have bs_surj : Function.Surjective b.hom := by
    exact (show ∀ (v : P) (w : Y) (e : i v = w), Function.Surjective (pointedStalkMap i v w e).hom from
      fun v w e => by subst w; exact i.stalkMap_surjective v) z y (f.fiberι_asFiber y)
  have ij : i ≫ f = j ≫ X.fromSpecResidueField (f y) := pullback.condition
  let l := Spec.preimage (P.fromSpecStalk z ≫ j)
  have comm : f.stalkMap y ≫ b = X.residue (f y) ≫ l := by
    apply ext_fromSpecStalk (f y)
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, bs, Category.assoc, ij, Spec.map_comp, Spec.map_preimage]
    simp only [Scheme.fromSpecResidueField, Category.assoc]
  have low : J ≤ RingHom.ker b.hom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change b (f.stalkMap y a) = 0
    have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom comm) a
    change b (f.stalkMap y a) = l (X.residue (f y) a) at e
    rw [e, show X.residue (f y) a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  let Q : CommRingCat := .of (S ⧸ J)
  haveI : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top (f.stalkMap y).hom).ne
  haveI : IsLocalRing (S ⧸ J) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  let mk : S ⟶ Q := CommRingCat.ofHom (Ideal.Quotient.mk J)
  letI : IsLocalHom mk.hom := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := J))
  let d : R →+* Q := mk.hom.comp (f.stalkMap y).hom
  let e := Ideal.Quotient.lift (maximalIdeal R) d (fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
  let t := Spec.map mk ≫ Y.fromSpecStalk y
  let s := Spec.map (CommRingCat.ofHom e)
  have w : t ≫ f = s ≫ X.fromSpecResidueField (f y) := by
    change (_ ≫ Y.fromSpecStalk y) ≫ f = Spec.map (CommRingCat.ofHom e) ≫ Spec.map (X.residue (f y)) ≫ X.fromSpecStalk (f y)
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    rfl
  let g : Spec Q ⟶ P := pullback.lift t s w
  have gi : g ≫ i = t := pullback.lift_fst ..
  have hz : g (closedPoint Q) = z := by
    apply i.isEmbedding.injective
    rw [show i (g (closedPoint Q)) = t (closedPoint Q) from congrArg (fun h : Spec Q ⟶ Y => h (closedPoint Q)) gi]
    change (Y.fromSpecStalk y) ((Spec.map mk) (closedPoint Q)) = i z
    rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint, f.fiberι_asFiber y]
  let h := (localFactor g z hz).choose
  have hh := (localFactor g z hz).choose_spec
  have comp : b ≫ h = mk := by
    apply ext_fromSpecStalk y
    rw [Spec.map_comp, Category.assoc, bs, ← Category.assoc, hh, gi]
  have high : RingHom.ker b.hom ≤ J := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change mk a = 0
    rw [← comp]
    change h (b a) = 0
    rw [show b a = 0 from ha, map_zero]
  exact (Ideal.quotEquivOfEq (le_antisymm low high)).trans (RingHom.quotientKerEquivOfSurjective bs_surj)

/-- The multiplier used in finite flat pullback is the geometric fibre-stalk length. -/
theorem fibreLength_eq_stalkLength {X Y : Scheme.{u}} (f : Y ⟶ X) (y : Y) :
    fibreLength f y =
      (Module.length ((f.fiber (f y)).presheaf.stalk (f.asFiber y))
        ((f.fiber (f y)).presheaf.stalk (f.asFiber y))).toNat := by
  let S := Y.presheaf.stalk y
  let J := localFibreIdeal f y
  let D := (f.fiber (f y)).presheaf.stalk (f.asFiber y)
  let e := fibreStalkEquiv f y
  letI : Algebra (S ⧸ J) D := e.toRingHom.toAlgebra
  apply congrArg ENat.toNat
  exact (Module.length_eq_of_surjective (M := S ⧸ J) Ideal.Quotient.mk_surjective).trans
    (((LinearEquiv.ofBijective (Algebra.linearMap (S ⧸ J) D) e.bijective).length_eq).trans
      (Module.length_eq_of_surjective (M := D) e.surjective))

end
end ConjectureEGeometry.FlatCurvePullback
