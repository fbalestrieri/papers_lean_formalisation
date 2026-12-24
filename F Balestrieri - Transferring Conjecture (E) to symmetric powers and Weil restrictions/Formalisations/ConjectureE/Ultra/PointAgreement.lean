import ConjectureE.Ultra.DegreeObstructions

/-! # Finite type witnesses for equality of point classes modulo an integer -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X S T V : Scheme.{0}} (p : X ⟶ space k) [IsProper p] (n : ℕ)

def valueAt (L : Type) [Field L] [Algebra k L] (x : space L ⟶ X) (hx : x ≫ p = toBase k L)
    (χ : CH0 (structureMap L p) →+ ZMod n) :=
  χ (RationalPoint.cls (structureMap L p) ⟨liftPoint p x hx,pullback.lift_snd ..⟩)

theorem valueAt_rat (L : Type) [Field L] [Algebra k L] (x : RationalPoint (structureMap L p))
    (h : (x.val ≫ projection L p) ≫ p = toBase k L)
    (χ : CH0 (structureMap L p) →+ ZMod n) :
    valueAt p n L (x.val ≫ projection L p) h χ = χ (RationalPoint.cls (structureMap L p) x) := by
  unfold valueAt
  congr 2
  apply Subtype.ext
  apply pullback.hom_ext
  · exact pullback.lift_fst ..
  exact (pullback.lift_snd ..).trans x.property.symm

/-- All fibres of the pair take the same value under every character with
values in ℤ/n. Only the indicated maps of schemes need to be transferred. -/
def Agreement (a b : T ⟶ X) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (z : space L ⟶ T)
    (ha : (z ≫ a) ≫ p = toBase k L) (hb : (z ≫ b) ≫ p = toBase k L)
    (χ : CH0 (structureMap L p) →+ ZMod n),
    valueAt p n L (z ≫ a) ha χ = valueAt p n L (z ≫ b) hb χ

def Linked (x y : S ⟶ X) : Prop :=
  ∃ (W : Scheme.{0}) (a b : W ⟶ X), LocallyOfFiniteType (a ≫ p) ∧
    a ≫ p = b ≫ p ∧ Agreement p n a b ∧ ∃ z : S ⟶ W, z ≫ a = x ∧ z ≫ b = y

variable {p n} {a b c : T ⟶ X} {x y w : S ⟶ X}

theorem Agreement.pull (h : Agreement p n a b) (f : V ⟶ T) :
    Agreement p n (f ≫ a) (f ≫ b) := by
  intro L _ _ z ha hb χ
  simp only [← Category.assoc] at ha hb ⊢
  exact h L (z ≫ f) ha hb χ

theorem Agreement.trans (h : Agreement p n a b) (g : Agreement p n b c)
    (e : a ≫ p = b ≫ p) : Agreement p n a c := by
  intro L _ _ z ha hc χ
  have hb : (z ≫ b) ≫ p = toBase k L := by rw [Category.assoc,← e,← Category.assoc,ha]
  exact (h L z ha hb χ).trans (g L z hb hc χ)

theorem Linked.pull (h : Linked p n x y) (f : V ⟶ S) : Linked p n (f ≫ x) (f ≫ y) := by
  obtain ⟨W,a,b,ha,he,h,z,rfl,rfl⟩ := h
  exact ⟨W,a,b,ha,he,h,f ≫ z,Category.assoc ..,Category.assoc ..⟩

theorem Linked.symm (h : Linked p n x y) : Linked p n y x := by
  obtain ⟨W,a,b,ha,he,h,z,rfl,rfl⟩ := h
  exact ⟨W,b,a,he ▸ ha,he.symm,fun L _ _ v hb ha χ => (h L v ha hb χ).symm,z,rfl,rfl⟩

theorem Linked.trans (h : Linked p n x y) (g : Linked p n y w) : Linked p n x w := by
  obtain ⟨W,a,b,ha,he,h,z,rfl,rfl⟩ := h
  obtain ⟨Y,c,d,hc,hd,g,v,hv,rfl⟩ := g
  let l := pullback.fst b c
  let r := pullback.snd b c
  have eq : l ≫ b = r ≫ c := pullback.condition
  haveI : LocallyOfFiniteType c := locallyOfFiniteType_of_comp c p
  have h' := h.pull l
  rw [eq] at h'
  have e : (l ≫ a) ≫ p = (r ≫ c) ≫ p := by
    rw [← eq,Category.assoc,he,Category.assoc]
  refine ⟨_,l ≫ a,r ≫ d,by rw [Category.assoc]; infer_instance,?_,
    h'.trans (g.pull r) e,pullback.lift z v hv.symm,?_,?_⟩
  · rw [e,Category.assoc,hd,Category.assoc]
  · exact pullback.lift_fst_assoc ..
  exact pullback.lift_snd_assoc ..

end
end ConjectureE.Ultra
