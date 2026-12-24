import Transfer.WeilCycles
import ConjectureE.Weil.ConjugateProjections
import Mathlib.RingTheory.Henselian

/-! # Closed points and embeddings of their residue fields -/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.ProjectiveWeil
open ConjectureE.Weil
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open ZeroCycle
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of K))

abbrev Points (Ω : Type) [Field Ω] [Algebra K Ω] := OverHom (toBase K Ω) p

variable [Algebra.IsAlgebraic K Ω] [IsSeparated p]

/-- Under an algebraic extension a geometric point has closed image. -/
def closed (a : Points p Ω) : ClosedPoint X := by
  refine ⟨a.val (IsLocalRing.closedPoint Ω),?_⟩
  haveI : IsIntegralHom (a.val ≫ p) := by
    rw [a.property, toBase, IsIntegralHom.SpecMap_iff]
    exact fun x => (Algebra.IsAlgebraic.isIntegral (K := K) (A := Ω)).isIntegral x
  haveI := UniversallyClosed.of_comp_of_isSeparated a.val p
  simpa only [Set.image_singleton] using a.val.isClosedMap _ (IsLocalRing.isClosed_singleton_closedPoint Ω)

/-- Embeddings of one fixed residue field give all the geometric points above it. -/
def fromEmbedding (x : ClosedPoint X) :
    letI : Algebra K (X.residueField x.val) := (residueMap p x.val).toAlgebra
    (X.residueField x.val →ₐ[K] Ω) → {a : Points p Ω // closed p a = x} := by
  letI : Algebra K (X.residueField x.val) := (residueMap p x.val).toAlgebra
  intro i
  refine ⟨⟨Spec.map (CommRingCat.ofHom i.toRingHom) ≫ X.fromSpecResidueField x.val,?_⟩,?_⟩
  · rw [Category.assoc,residue_over_base p x,toBase,toBase,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext i.comp_algebraMap)
  · apply Subtype.ext
    exact X.fromSpecResidueField_apply x.val ((Spec.map (CommRingCat.ofHom i.toRingHom)) (IsLocalRing.closedPoint Ω))

theorem fromEmbedding_bijective (x : ClosedPoint X) :
    Function.Bijective (fromEmbedding (Ω := Ω) p x) := by
  letI : Algebra K (X.residueField x.val) := (residueMap p x.val).toAlgebra
  constructor
  · intro i j h
    have e : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ X.fromSpecResidueField x.val =
        Spec.map (CommRingCat.ofHom j.toRingHom) ≫ X.fromSpecResidueField x.val :=
      congrArg (fun a => a.val.val) h
    have h' := (cancel_mono (X.fromSpecResidueField x.val)).mp e
    exact AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective h'))
  · clear this
    rintro ⟨a,rfl⟩
    let x := closed p a
    letI : Algebra K (X.residueField x.val) := (residueMap p x.val).toAlgebra
    let r := X.descResidueField (Scheme.stalkClosedPointTo a.val)
    have h : Spec.map r ≫ X.fromSpecResidueField x.val = a.val :=
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω X a.val
    have e : Spec.preimage (X.fromSpecResidueField x.val ≫ p) ≫ r =
        CommRingCat.ofHom (algebraMap K Ω) := by
      apply Spec.map_injective
      rw [Spec.map_comp,Spec.map_preimage,← Category.assoc,h]
      exact a.property
    let i : X.residueField x.val →ₐ[K] Ω :=
      { r.hom with commutes' := fun t => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) t }
    exact ⟨i,Subtype.ext (Subtype.ext h)⟩

/-- Changing an embedding of the residue field is the action of an
automorphism of the algebraic closure. -/
theorem conjugate [Normal K Ω] (a b : Points p Ω) (h : closed p a = closed p b) :
    ∃ g : Gal(Ω/K), fieldMap g.toAlgHom ≫ a.val = b.val := by
  let x := closed p b
  letI : Algebra K (X.residueField x.val) := (residueMap p x.val).toAlgebra
  obtain ⟨i,hi⟩ := (fromEmbedding_bijective (Ω := Ω) p x).2 ⟨a,h⟩
  obtain ⟨j,hj⟩ := (fromEmbedding_bijective (Ω := Ω) p x).2 ⟨b,rfl⟩
  have ha : fieldMap i ≫ X.fromSpecResidueField x.val = a.val := congrArg (fun t => t.val.val) hi
  have hb : fieldMap j ≫ X.fromSpecResidueField x.val = b.val := congrArg (fun t => t.val.val) hj
  obtain ⟨g,hg⟩ := transitive_embeddings i j
  exact ⟨g,by rw [← ha,← Category.assoc,fieldMap_conjugate i j g hg,hb]⟩

/-- Fibre cardinalities are the actual degrees of closed points. -/
def geometric (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    [CharZero K] [LocallyOfFiniteType p] : GeometricPoints p (Points p Ω) where
  proj := closed p
  card x := by
    letI : Algebra K (X.residueField x.val) := (residueMap p x.val).toAlgebra
    letI : Module.Finite K (X.residueField x.val) := residueMap_finite p x
    haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
    let e := Equiv.ofBijective _ (fromEmbedding_bijective (Ω := Ω) p x)
    rw [← Nat.card_congr e,Nat.card_eq_fintype_card,AlgHom.card,degree_point]
    rfl

end ConjectureE.Transfer.Weil
