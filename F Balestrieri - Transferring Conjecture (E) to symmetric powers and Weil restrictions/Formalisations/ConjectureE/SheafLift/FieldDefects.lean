import ConjectureE.SheafLift.ChartLifting
import ConjectureE.SheafLift.TorsorClasses

/-! # Finite Galois factor sets for the étale Brauer group of a field -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] field_etale inverse_left inverse_additive

variable {k K : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]

abbrev FieldH2 (k : Type) [Field k] := Sheaf.H.{0} (gm k) 2

/-- A factor set on a finite Galois extension describing the class on the
small étale site. No choice of a normalized cocycle is imposed. -/
def FieldDefect (a : FieldH2 k) (c : Gal(K/k) → Gal(K/k) → Kˣ) : Prop :=
  ∃ x : global (two (gm k)), cohom (gm k) x = a ∧
    HasDefect (gm k) (onField k K) (res _ (overTop k K) x) (fun g h => unit k K (c g h))

variable {a b : FieldH2 k} {c d : Gal(K/k) → Gal(K/k) → Kˣ}

theorem FieldDefect.cocycle (h : FieldDefect a c) : Tsen.Cocycle c := by
  obtain ⟨x,_,e⟩ := h
  intro g l m
  have H := e.cocycle (field_torsor k K).mul g l m
  rw [onField,res_unit,← unit_mul,← unit_mul] at H
  exact congrArg Units.val ((unit_bijective k K).injective H)

theorem realize_field_defect (hc : Tsen.Cocycle c) : ∃ a : FieldH2 k, FieldDefect a c := by
  obtain ⟨x,hx⟩ := (field_torsor k K).realize_defect (A := gm k) (fun g h => unit k K (c g h))
    (fun g h l => by
      rw [onField,res_unit,← unit_mul,← unit_mul]
      exact congrArg (unit k K) (Units.ext (hc g h l)))
  exact ⟨_,x,rfl,hx⟩

theorem FieldDefect.unique (h : FieldDefect a c) (h' : FieldDefect b c) : a = b := by
  obtain ⟨x,rfl,e⟩ := h
  obtain ⟨y,rfl,f⟩ := h'
  exact cohom_eq.mpr ((field_torsor k K).lift (by rw [map_sub]; exact e.sub f))

theorem FieldDefect.mul (h : FieldDefect a c) (h' : FieldDefect b d) :
    FieldDefect (a+b) (fun g l => c g l * d g l) := by
  obtain ⟨x,rfl,e⟩ := h
  obtain ⟨y,rfl,f⟩ := h'
  refine ⟨x+y,map_add (cohomMap _) x y,?_⟩
  simp_rw [map_add,unit_mul]
  exact e.add f

theorem FieldDefect.zero_iff (h : FieldDefect a c) : a = 0 ↔ Tsen.Split c := by
  obtain ⟨x,rfl,e⟩ := h
  rw [cohom_vanish,(field_torsor k K).boundary_iff e (pid_lift k K)]
  constructor
  · rintro ⟨y,hy⟩
    choose z hz using fun g => (unit_bijective k K).surjective (y g)
    refine ⟨z,fun g l => ?_⟩
    have H := sub_eq_iff_eq_add.mp (hy g l)
    rw [← hz,← hz,← hz,onField,res_unit,add_comm,← unit_mul,← unit_mul] at H
    exact congrArg Units.val ((unit_bijective k K).injective H)
  rintro ⟨z,hz⟩
  refine ⟨fun g => unit k K (z g),fun g l => ?_⟩
  rw [sub_eq_iff_eq_add,onField,res_unit,add_comm,← unit_mul,← unit_mul]
  exact congrArg (unit k K) (Units.ext (hz g l))

theorem FieldDefect.pow (h : FieldDefect a c) (n : ℕ) :
    FieldDefect (n • a) (fun g l => (c g l)^n) := by
  induction n with
  | zero =>
    simp_rw [zero_smul,pow_zero]
    refine ⟨0,map_zero (cohomMap _),0,fun _ => 0,?_,fun g => ?_,fun g l => ?_⟩
    · rw [map_zero,map_zero]
    · rw [map_zero,map_zero,sub_zero]
    dsimp only
    rw [unit_one,map_zero,map_zero,add_zero,sub_zero]
  | succ n ih =>
    simp_rw [succ_nsmul,pow_succ]
    exact ih.mul h

theorem FieldDefect.annihilated (h : FieldDefect a c) [Fintype Gal(K/k)] :
    Fintype.card Gal(K/k) • a = 0 := by
  apply (h.pow _).zero_iff.mpr
  refine ⟨fun g => ∏ l, c g l,fun g l => ?_⟩
  have H := Finset.prod_congr (s₁ := Finset.univ) rfl (fun m _ => h.cocycle g l m)
  have he : (∏ m, (c g (l*m) : K)) = ∏ m, (c g m : K) :=
    Fintype.prod_equiv (Equiv.mulLeft l) _ _ (fun _ => rfl)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,he] at H
  rw [Units.coe_prod,Units.coe_prod,Units.coe_prod,map_prod,Units.val_pow_eq_pow_val]
  exact H

theorem FieldDefect.torsion (h : FieldDefect a c) : a ∈ AddCommGroup.torsion (FieldH2 k) := by
  letI := Fintype.ofFinite Gal(K/k)
  exact (AddCommGroup.mem_torsion _ _).mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_,Fintype.card_pos,h.annihilated⟩)

theorem field_defect_exists (a : FieldH2 k) (Ω : Type) [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] [IsGalois k Ω] :
    ∃ (E : FiniteGaloisIntermediateField k Ω) (c : Gal(E/k) → Gal(E/k) → Eˣ), FieldDefect a c := by
  obtain ⟨z,rfl⟩ := represented a
  obtain ⟨B,_,_,_,x,hx⟩ := affine_top (last (gm k)) z
  obtain ⟨E,⟨f⟩⟩ := finite_point k Ω (R := k) (B := B)
  have hl : Lifts (gm k) (value z (test k E)) :=
    ⟨res _ (arrow f) x,by rw [natural,hx,res_value]⟩
  obtain ⟨c,hc⟩ := has_defect_of_lift (field_torsor k E).mul
    (fun g => res_value z (onField k E g)) hl (pid_lift k E)
  choose d hd using fun g l => (unit_bijective k E).surjective (c g l)
  refine ⟨E,d,_,cohom_value z,?_⟩
  simp_rw [res_value,hd]
  exact hc

theorem field_torsion [CharZero k] (a : FieldH2 k) : a ∈ AddCommGroup.torsion (FieldH2 k) := by
  obtain ⟨_,_,h⟩ := field_defect_exists a (AlgebraicClosure k)
  exact h.torsion

theorem realize_brauer_defect (hc : Tsen.Cocycle c) : ∃ a : Brauer (space k), FieldDefect a.val c := by
  obtain ⟨a,h⟩ := realize_field_defect hc
  exact ⟨⟨a,h.torsion⟩,h⟩

end
end ConjectureE.SheafLift
