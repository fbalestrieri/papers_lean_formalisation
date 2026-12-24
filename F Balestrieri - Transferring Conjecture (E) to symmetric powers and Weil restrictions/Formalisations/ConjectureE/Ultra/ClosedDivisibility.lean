import ConjectureE.Ultra.FiniteLink

/-! # Divisibility of degree-zero cycles over algebraically closed fields -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Ultra
open Infinitesimal SheafLift ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ space k) [IsProper p]
    {n : ℕ} (x y : RationalPoint p)

theorem linked_character (h : Linked p n x.val y.val) (χ : CH0 p →+ ZMod n) :
    χ (RationalPoint.cls p x) = χ (RationalPoint.cls p y) := by
  obtain ⟨W,a,b,_,_,e,z,ha,hb⟩ := h
  have hx : (z ≫ a) ≫ p = toBase k k := by rw [ha,x.property,toBase_self]
  have hy : (z ≫ b) ≫ p = toBase k k := by rw [hb,y.property,toBase_self]
  let t := CH0.transfer p k (CH0.normDescends p k)
  have he := e k z hx hy (χ.comp t)
  change χ (t (CH0.upstairs p (z ≫ a) hx)) = χ (t (CH0.upstairs p (z ≫ b) hy)) at he
  rw [show t = _ from rfl,CH0.transfer_upstairs,CH0.transfer_upstairs] at he
  simp only [ha,hb] at he
  exact he

variable [CharZero k] [IsAlgClosed k] [Smooth p] [GeometricallyIntegral p]

theorem closed_link (hn : 0 < n) : Linked p n x.val y.val := by
  obtain ⟨D,_,j,hj,h⟩ := linked_finite p n (𝟙 (space k)) x.val y.val
    (CurveMap.Plane.etale_agreement p n hn) x.property y.property
  haveI : IsIso (CommRingCat.ofHom j) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (IsAlgClosed.ringHom_bijective_of_isIntegral j hj.to_isIntegral)
  have hl := h.pull (inv (spec j))
  rwa [IsIso.inv_hom_id_assoc,IsIso.inv_hom_id_assoc] at hl

theorem closed_prime (hn : Nat.Prime n) :
    ModN.mkQ n (RationalPoint.cls p x) = ModN.mkQ n (RationalPoint.cls p y) := by
  by_contra h
  obtain ⟨χ,hχ⟩ := CH0.separate_mod hn h
  rw [linked_character p x y (closed_link p x y hn.pos) χ,sub_self] at hχ
  letI : Fact n.Prime := ⟨hn⟩
  exact zero_ne_one hχ

include x in
theorem closed_degree (hn : 0 < n) :
    Function.Injective (reduceMap (dvd_refl n) (CH0.degree p)) := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one =>
    intro u v _
    obtain ⟨a,rfl⟩ : ∃ a : CH0 p, ModN.mkQ 1 a = u := Submodule.Quotient.mk_surjective _ _
    obtain ⟨b,rfl⟩ : ∃ b : CH0 p, ModN.mkQ 1 b = v := Submodule.Quotient.mk_surjective _ _
    exact (mkQ_eq_iff _ _ _).mpr ⟨_,(one_smul _ _).symm⟩
  | prime l hl =>
    rw [injective_degree_iff _ _ (RationalPoint.degree p x)]
    apply CH0.degree_formula
    intro z
    obtain ⟨y,rfl⟩ := (pointEquivClosedPoint p).surjective z
    change ModN.mkQ l (CH0.mk p (ZeroCycles.point (rationalClosedPoint p y.val y.property))) =
      ZeroCycle.degree p (ZeroCycles.point (rationalClosedPoint p y.val y.property)) • _
    rw [← RationalPoint.section_point p y,degree_sectionCycle,one_smul]
    exact closed_prime p y x hl
  | mul a b ha hb =>
    have H := Nat.pos_of_mul_pos_right hn
    exact injective_degree_mul _ H (ha H) (hb (Nat.pos_of_mul_pos_left hn))

end
end ConjectureE.Ultra
