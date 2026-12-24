import Transfer.WeilKummerCoordinates
import Transfer.WeilExteriorExtension

/-! # Coordinate sections of products over field extensions

Fix all coordinates except i at a point of the product over E. After
base change to the algebraic closure, the i-th projection is the
identity, and each other projection factors through the ground point.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureEGeometry.ProjectiveWeil (OverHom)
namespace ConjectureE.Transfer.Weil.SchemeProduct
open SheafLift SheafLift.Third SheafLift.RootTrace Infinitesimal Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {I k : Type} [Field k] {X : I → Scheme.{0}} {Y : Scheme.{0}}
    {p : ∀ i, X i ⟶ space k} {q : Y ⟶ space k} (D : SchemeProduct p q) (i : I)
    (E : Type) [Field E] [Algebra k E]

structure CoordinateSection where
  f : scalarExtension E (p i) ⟶ Y
  overBase : f ≫ q = extensionStructure E (p i) ≫ fieldExtensionMap E
  fixed : f ≫ (D.proj i).val = extensionProjection E (p i)
  other : ∀ j, j ≠ i → ∃ z : space E ⟶ X j,
    z ≫ p j = fieldExtensionMap E ∧ f ≫ (D.proj j).val = extensionStructure E (p i) ≫ z

/-- An arithmetic section exists as soon as the product has an E-point. -/
theorem coordinate_section (x : space E ⟶ Y) (hx : x ≫ q = fieldExtensionMap E) :
    Nonempty (CoordinateSection D i E) := by
  classical
  let T := extensionStructure E (p i) ≫ fieldExtensionMap (K := k) E
  let v : OverHom T (p i) := ⟨extensionProjection E (p i),pullback.condition⟩
  let z (j : I) := x ≫ (D.proj j).val
  have hz (j : I) : z j ≫ p j = fieldExtensionMap E := by
    unfold z
    rw [Category.assoc,(D.proj j).property,hx]
  let w (j : I) : OverHom T (p j) := ⟨extensionStructure E (p i) ≫ z j,by
    rw [Category.assoc,hz]⟩
  let u := Function.update w i v
  refine ⟨⟨(D.lift T u).val,(D.lift T u).property,?_,?_⟩⟩
  · rw [D.lift_proj]
    unfold u
    rw [Function.update_self]
  · intro j hj
    refine ⟨z j,hz j,?_⟩
    rw [D.lift_proj]
    unfold u
    rw [Function.update_of_ne hj]

namespace CoordinateSection

variable {D i E} (s : CoordinateSection D i E)
local notation "F" => AlgebraicClosure k

def geometric (a : E →ₐ[k] F) : geometricSpace (p i) ⟶ geometricSpace q :=
  pullback.lift (scalarMap (p i) a ≫ s.f) (geometricStructure (p i)) (by
    rw [Category.assoc,s.overBase,← Category.assoc,scalarMap_snd,Category.assoc,spec_over])

theorem geometric_fst (a : E →ₐ[k] F) :
    s.geometric a ≫ extensionProjection F q = scalarMap (p i) a ≫ s.f :=
  pullback.lift_fst ..

theorem geometric_snd (a : E →ₐ[k] F) :
    s.geometric a ≫ extensionStructure F q = extensionStructure F (p i) :=
  pullback.lift_snd ..

theorem geometric_fixed (a : E →ₐ[k] F) :
    s.geometric a ≫ ((D.scalar F).proj i).val = 𝟙 _ := by
  have he : ((D.scalar F).proj i).val ≫ extensionProjection F (p i) =
      extensionProjection F q ≫ (D.proj i).val := D.scalar_proj F i
  have hs : ((D.scalar F).proj i).val ≫ extensionStructure F (p i) =
      extensionStructure F q := ((D.scalar F).proj i).property
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ extensionProjection F (p i) = 𝟙 _ ≫ extensionProjection F (p i)
    rw [Category.assoc,he,← Category.assoc,geometric_fst,Category.assoc,s.fixed,
      scalarMap_fst,Category.id_comp]
  · change (_ ≫ _) ≫ extensionStructure F (p i) = 𝟙 _ ≫ extensionStructure F (p i)
    rw [Category.assoc,hs,geometric_snd,Category.id_comp]

theorem geometric_other (a : E →ₐ[k] F) :
    Kummer.OffAxis (fun j => ((D.scalar F).proj j).val) i (geometricStructure (p i))
      (s.geometric a) := by
  intro j hj
  obtain ⟨z,hz,hf⟩ := s.other j hj
  have h : (spec a.toRingHom ≫ z) ≫ p j = 𝟙 _ ≫ fieldExtensionMap F := by
    rw [Category.assoc,hz,spec_over,Category.id_comp]
  let y := pullback.lift _ _ h
  have he : ((D.scalar F).proj j).val ≫ extensionProjection F (p j) =
      extensionProjection F q ≫ (D.proj j).val := D.scalar_proj F j
  have hs : ((D.scalar F).proj j).val ≫ extensionStructure F (p j) =
      extensionStructure F q := ((D.scalar F).proj j).property
  refine ⟨y,?_⟩
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ extensionProjection F (p j) = (_ ≫ y) ≫ pullback.fst _ _
    rw [Category.assoc,he,← Category.assoc,geometric_fst,Category.assoc,hf,
      ← Category.assoc,scalarMap_snd,Category.assoc,Category.assoc,pullback.lift_fst]
  · change (_ ≫ _) ≫ extensionStructure F (p j) = (_ ≫ y) ≫ pullback.snd _ _
    rw [Category.assoc,hs,geometric_snd,Category.assoc,pullback.lift_snd,Category.comp_id]

end CoordinateSection
end
end ConjectureE.Transfer.Weil.SchemeProduct
