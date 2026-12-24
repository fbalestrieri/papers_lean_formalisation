import ConjectureE.Divisor.RealizeUnits
import ConjectureE.CurveMap.StalkCentre

/-! # Evaluating units at field-valued points and stalks -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder
open scoped nonZeroDivisors
namespace ConjectureE.Divisor
open CurveMap Infinitesimal SheafLift UniqueFactorizationMonoid
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}}

variable {A B : CommRingCat.{0}}

abbrev unitsOf (p : S ⟶ T) := Units.map p.appTop.hom.toMonoidHom

abbrev unitValue (p : Spec A ⟶ T) : Γ(T,⊤)ˣ →* Aˣ :=
  Units.map (p.appTop ≫ (Scheme.ΓSpecIso A).hom).hom.toMonoidHom

theorem unitValue_comp (p : Spec A ⟶ T) (q : T ⟶ X) (u : Γ(X,⊤)ˣ) :
    unitValue (p ≫ q) u = unitValue p (unitsOf q u) := by
  unfold unitValue unitsOf
  rw [Scheme.Hom.comp_appTop]
  rfl

theorem unitValue_spec (i : A ⟶ B) (p : Spec A ⟶ T) (u : Γ(T,⊤)ˣ) :
    unitValue (Spec.map i ≫ p) u = Units.map i.hom.toMonoidHom (unitValue p u) := by
  unfold unitValue
  rw [Scheme.Hom.comp_appTop,Category.assoc,Scheme.ΓSpecIso_naturality]
  rfl

theorem unitValue_germ (t : T) (u : Γ(T,⊤)ˣ) :
    (unitValue (T.fromSpecStalk t) u).val = T.presheaf.germ ⊤ t trivial u.val := by
  unfold unitValue
  rw [Scheme.fromSpecStalk_appTop]
  simp only [homOfLE_refl,op_id,Category.assoc]
  erw [CategoryTheory.Functor.map_id,Category.id_comp,Iso.inv_hom_id,Category.comp_id]
  rfl

theorem unitValue_generic [IsIntegral X] (g : Spec X.functionField ⟶ T) (f : T ⟶ X)
    [Mono f] (hg : g ≫ f = genericMorphism X) (x : X) (l : Spec (X.presheaf.stalk x) ⟶ T)
    (hl : l ≫ f = X.fromSpecStalk x) (u : Γ(T,⊤)ˣ) :
    unitValue g u = atField x (unitValue l u) := by
  have E : g = genericTo X x ≫ l := (cancel_mono f).mp
    (by rw [Category.assoc,hl,hg,genericTo_stalk])
  rw [E,genericTo,unitValue_spec]
  rfl

theorem on_open [IsIntegral X] (g : Spec X.functionField ⟶ T) (f : T ⟶ X)
    [Mono f] [∀ t, IsIso (f.stalkMap t)] (hg : g ≫ f = genericMorphism X) (u : Γ(T,⊤)ˣ) :
    Realizes f (unitValue g u) u := by
  intro t
  let l := Spec.map (inv (f.stalkMap t)) ≫ T.fromSpecStalk t
  have e : l ≫ f = X.fromSpecStalk (f t) := by
    unfold l
    rw [Category.assoc,← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Spec.map_comp_assoc,IsIso.hom_inv_id,Spec.map_id,Category.id_comp]
  refine ⟨unitValue l u,(unitValue_generic g f hg _ l e u).symm,?_⟩
  unfold l
  rw [unitValue_spec,← unitValue_germ]
  exact (ConcreteCategory.congr_hom (IsIso.inv_hom_id (f.stalkMap t)) _).symm

theorem Realizes.at_generic [IsIntegral X] (g : Spec X.functionField ⟶ T) {f : T ⟶ X}
    [Mono f] [∀ t, IsIso (f.stalkMap t)] (hg : g ≫ f = genericMorphism X) {a : X.functionFieldˣ} {u : Γ(T,⊤)ˣ}
    (h : Realizes f a u) : unitValue g u = a := by
  let t := g (IsLocalRing.closedPoint X.functionField)
  obtain ⟨v,e,hv⟩ := h t
  obtain ⟨w,e',hw⟩ := on_open g f hg u t
  have E : v = w := Units.ext ((ConcreteCategory.bijective_of_isIso (f.stalkMap t)).1
    (hv.symm.trans hw))
  rw [← e,← e',E]

theorem regular_near [IsIntegral X] {x : X} {a : X.functionFieldˣ} (ha : a ∈ Regular x) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ t ∈ U, a ∈ Regular t := by
  obtain ⟨v,rfl⟩ := ha
  obtain ⟨W,hx,r,hr⟩ := X.presheaf.exists_germ_eq v.val
  refine ⟨X.basicOpen r,(X.mem_basicOpen r x hx).mpr (by rw [hr]; exact v.isUnit),?_⟩
  intro t ht
  have hm := X.basicOpen_le r ht
  have hu := (X.mem_basicOpen r t hm).mp ht
  have e := form_germ hm hx r
  rw [hr] at e
  exact ⟨hu.unit,Units.ext e⟩

end
end ConjectureE.Divisor
