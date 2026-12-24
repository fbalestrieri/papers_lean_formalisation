import Transfer.BirationalGraph

/-! # Chow action of a resolved graph and compatibility with field extension -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry
open scoped Polynomial
namespace ConjectureE.Transfer.Birational
open GeometricModels.Modification ZeroCycle Family Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {k K : Type} [Field k] [Field K]

open Scheme.IdealSheafData
open Scheme.BlowUpSequence

open TopologicalSpace CurveMap ChowFiniteOrder ProjectiveSpace

variable {U V : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k}

namespace Graph

variable [CharZero k] [IsProper p] [IsProper q] (G : Graph p q)

abbrev source : G.V ⟶ space k := G.fst ≫ p

instance proper_source : IsProper G.source := G.variety.proper
instance proper_fst : IsProper G.fst := G.universal.proper
instance proper_snd : IsProper G.snd := by
  haveI : IsProper (G.snd ≫ q) := G.comm.symm ▸ G.variety.proper
  exact IsProper.of_comp G.snd q

def lift : CH0 p ≃+ CH0 G.source :=
  (AddEquiv.ofBijective (CH0.push G.source p G.fst rfl)
    (G.universal.chow (IsPullback.of_horiz_isIso
      (show CommSq (𝟙 G.V) G.fst G.fst (𝟙 X) from ⟨by simp⟩)) p G.source rfl)).symm

omit [IsProper q] in
@[simp] theorem push_lift (z : CH0 p) :
    CH0.push G.source p G.fst rfl (G.lift z) = z :=
  G.lift.symm_apply_apply _

/-- The action of the graph on zero-cycles modulo rational equivalence. -/
def action : CH0 p →+ CH0 q :=
  (CH0.push G.source q G.snd G.comm).comp G.lift.toAddMonoidHom

@[simp] theorem degree (z : CH0 p) : CH0.degree q (G.action z) = CH0.degree p z := by
  change CH0.degree q (CH0.push G.source q G.snd G.comm (G.lift z)) = _
  rw [CH0.degree_push,← CH0.degree_push G.source p G.fst rfl,G.push_lift]

variable (L : Type) [Field L] [Algebra k L] [CharZero L]

abbrev fstL := extendMap L G.source p G.fst rfl
abbrev sndL := extendMap L G.source q G.snd G.comm

instance proper_fstL : IsProper (G.fstL L) :=
  MorphismProperty.of_isPullback (extendMap_square L G.source p G.fst rfl).flip G.proper_fst
instance proper_sndL : IsProper (G.sndL L) :=
  MorphismProperty.of_isPullback (extendMap_square L G.source q G.snd G.comm).flip G.proper_snd

def liftAt : CH0 (structureMap L p) ≃+ CH0 (structureMap L G.source) :=
  (AddEquiv.ofBijective
    (CH0.push _ _ (G.fstL L) (extendMap_snd L G.source p G.fst rfl))
    (G.universal.chow (extendMap_square L G.source p G.fst rfl).flip _ _ _)).symm

/-- The action of the scalar extension of the graph. -/
def actionAt : CH0 (structureMap L p) →+ CH0 (structureMap L q) :=
  (CH0.push _ _ (G.sndL L) (extendMap_snd L G.source q G.snd G.comm)).comp
    (G.liftAt L).toAddMonoidHom

omit [IsProper q] in
theorem scalar_lift (z : CH0 p) :
    CH0.scalarExtension L G.source (G.lift z) = G.liftAt L (CH0.scalarExtension L p z) := by
  apply (G.liftAt L).symm.injective
  rw [AddEquiv.symm_apply_apply]
  change CH0.push _ _ (G.fstL L) (extendMap_snd L G.source p G.fst rfl) _ = _
  exact (CH0.scalarExtension_push L G.source p G.fst rfl (G.lift z)).symm.trans
    (congrArg (CH0.scalarExtension L p) (G.push_lift z))

theorem scalar_action (z : CH0 p) :
    CH0.scalarExtension L q (G.action z) = G.actionAt L (CH0.scalarExtension L p z) := by
  change CH0.scalarExtension L q (CH0.push G.source q G.snd G.comm (G.lift z)) =
    CH0.push _ _ (G.sndL L) (extendMap_snd L G.source q G.snd G.comm)
      (G.liftAt L (CH0.scalarExtension L p z))
  rw [← G.scalar_lift]
  exact CH0.scalarExtension_push L G.source q G.snd G.comm (G.lift z)
variable {G} {L} {j : U ⟶ X} {t : U ⟶ Y}

omit [CharZero k] in
/-- On field-valued points in the domain the graph acts by literal evaluation. -/
theorem point (H : G.Extends j t) (x : RationalPoint (structureMap L p))
    (y : RationalPoint (structureMap L q)) (u : space L ⟶ U)
    (hx : x.val ≫ projection L p = u ≫ j) (hy : y.val ≫ projection L q = u ≫ t) :
    G.actionAt L (RationalPoint.cls _ x) = RationalPoint.cls _ y := by
  obtain ⟨w,hw⟩ := G.universal.lift.change
    (extendMap_square L G.source p G.fst rfl).flip L x.val
  have hw' : w ≫ structureMap L G.source = 𝟙 _ := by
    rw [← extendMap_snd L G.source p G.fst rfl,← Category.assoc,hw,x.property]
  have hwx : (w ≫ projection L G.source) ≫ G.fst = u ≫ j := by
    rw [Category.assoc,← extendMap_fst L G.source p G.fst rfl,← Category.assoc,hw,hx]
  have hwy : w ≫ G.sndL L = y.val := by
    apply pullback.hom_ext
    · change _ ≫ projection L q = _ ≫ projection L q
      rw [Category.assoc,extendMap_fst,← Category.assoc,H _ u hwx,hy]
    change _ ≫ structureMap L q = _ ≫ structureMap L q
    rw [Category.assoc,extendMap_snd,hw',y.property]
  let z : RationalPoint (structureMap L G.source) := ⟨w,hw'⟩
  have hz : G.liftAt L (RationalPoint.cls _ x) = RationalPoint.cls _ z := by
    apply (G.liftAt L).symm.injective
    rw [AddEquiv.symm_apply_apply]
    change _ = CH0.push _ _ (G.fstL L) (extendMap_snd L G.source p G.fst rfl) (RationalPoint.cls _ z)
    rw [RationalPoint.push]
    exact congrArg (RationalPoint.cls _) (Subtype.ext hw.symm)
  change CH0.push _ _ (G.sndL L) (extendMap_snd L G.source q G.snd G.comm)
    (G.liftAt L (RationalPoint.cls _ x)) = _
  rw [hz,RationalPoint.push]
  exact congrArg (RationalPoint.cls _) (Subtype.ext hwy)

/-- A global class congruent locally to a point of the domain gives a
global image congruent to its prescribed value, for every modulus. -/
theorem congr (H : G.Extends j t) (x : RationalPoint (structureMap L p))
    (y : RationalPoint (structureMap L q)) (u : space L ⟶ U)
    (hx : x.val ≫ projection L p = u ≫ j) (hy : y.val ≫ projection L q = u ≫ t)
    {n : ℕ} (z : CH0 p)
    (h : ModN.mkQ n (CH0.scalarExtension L p z) = ModN.mkQ n (RationalPoint.cls _ x)) :
    ModN.mkQ n (CH0.scalarExtension L q (G.action z)) = ModN.mkQ n (RationalPoint.cls _ y) := by
  rw [G.scalar_action,← point H x y u hx hy]
  exact congrArg (reduceMap (dvd_refl n) (G.actionAt L)) h

end Graph

end
end ConjectureE.Transfer.Birational
