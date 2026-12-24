import ConjectureE.GeometricCohomology.Restriction.HyperplaneConnecting

/-! # Euler characteristic estimates and nonzero sections -/

namespace ConjectureE.GeometricCohomology.Lefschetz.Cartan
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open Topology Filter Metric Complex
variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s t u : Set M} {x : M} {n m : ℕ}

variable {A : Arcs M} {B : Arcs N} {ι κ J : Type}

namespace Adapted

variable {T : Twist A ι} {j : Arrow B A} (D : Adapted T j) {k : ℕ}

open Module LinearMap

theorem alternating {U V W H R S : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup H] [AddCommGroup R] [AddCommGroup S]
    [Module ℂ U] [Module ℂ V] [Module ℂ W] [Module ℂ H] [Module ℂ R] [Module ℂ S]
    [Module.Finite ℂ V] [Module.Finite ℂ W]
    [Module.Finite ℂ H] [Module.Finite ℂ R] [Module.Finite ℂ S]
    (a : U →ₗ[ℂ] V) (b : V →ₗ[ℂ] W) (c : W →ₗ[ℂ] H)
    (d : H →ₗ[ℂ] R) (e : R →ₗ[ℂ] S)
    (ha : Function.Injective a) (hb : ∀ x, b (a x) = 0)
    (hc : ∀ x, c x = 0 → x ∈ range b) (hd : ∀ x, d (c x) = 0)
    (he : ∀ x, e x = 0 → x ∈ range d) :
    ((finrank ℂ U : ℤ) - finrank ℂ H) + ((finrank ℂ W : ℤ) - finrank ℂ S) ≤
      (finrank ℂ V : ℤ) - finrank ℂ R := by
  have i := finrank_range_of_inj ha
  have h₁ := Submodule.finrank_mono (show range a ≤ ker b by
    rintro _ ⟨x,rfl⟩; exact hb x)
  have h₂ := Submodule.finrank_mono (show ker c ≤ range b from fun x hx => hc x hx)
  have h₃ := Submodule.finrank_mono (show range c ≤ ker d by
    rintro _ ⟨x,rfl⟩; exact hd x)
  have h₄ := Submodule.finrank_mono (show ker e ≤ range d from fun x hx => he x hx)
  have h₅ := (range e).finrank_le
  have j := b.finrank_range_add_finrank_ker
  have k := c.finrank_range_add_finrank_ker
  have l := d.finrank_range_add_finrank_ker
  have m := e.finrank_range_add_finrank_ker
  omega

variable [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]

include D in
theorem rise (a : Modelled A n) (b : Modelled B m) (k : ℕ) :
    (T.level k).lowEuler + ((T.pull j).level (k+1)).lowEuler ≤ (T.level (k+1)).lowEuler := by
  haveI := Line.finite_sections a (T.level (k+1))
  haveI := Line.finite_sections b ((T.level (k+1)).pull j)
  haveI := Line.finite_h1 a (T.level k)
  haveI := Line.finite_h1 a (T.level (k+1))
  haveI := Line.finite_h1 b ((T.level (k+1)).pull j)
  change (T.level k).lowEuler + ((T.level (k+1)).pull j).lowEuler ≤ _
  exact alternating (D.pushSection k) ((T.level (k+1)).pullSection j) (D.connect k)
    (D.pushH1 k) ((T.level (k+1)).pullH1 j) (D.push_injective k) D.pull_push
      D.ker_connect D.push_connect D.ker_pull

end Adapted

namespace Twist

def Growing (T : Twist A ι) : Prop := ∀ᶠ k : ℕ in atTop, 0 < (T.level k).lowEuler

variable {T : Twist A ι} {j : Arrow B A} [CompactSpace M] [T2Space M]
    [CompactSpace N] [T2Space N]

theorem grow (D : Adapted T j) (a : Modelled A n) (b : Modelled B m)
    (h : (T.pull j).Growing) : T.Growing := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  have he (r : ℕ) : (T.level k).lowEuler + r ≤ (T.level (k + r)).lowEuler := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h₁ := D.rise a b (k + r)
      have h₂ := hk (k + r + 1) (by omega)
      rw [← Nat.add_assoc]
      omega
  refine eventually_atTop.2 ⟨k + ((T.level k).lowEuler.natAbs + 1),?_⟩
  intro l hl
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ l by omega)
  have := he r
  omega

omit [CompactSpace N] [T2Space N] in
theorem grow_of_refine (a : Modelled A n) (R : Refinement T.U J)
    (h : (T.refineTo R).Growing) : T.Growing := by
  exact h.mono fun k hk => lt_of_lt_of_le hk ((T.level k).refine_euler R a)

section Discrete

variable [DiscreteTopology M]

omit [CompactSpace M] [T2Space M] in
theorem hol_discrete (f : M → ℂ) : Hol A f s := by
  intro x _
  refine (holAt_const (f x)).congr ?_
  rw [nhds_discrete]
  exact eventually_pure.mpr rfl

omit [CompactSpace M] [T2Space M] in
theorem trivial_discrete (L : Line A ι) : Subsingleton L.H1 := by
  have H (t : L.H1) : t = 0 := by
    obtain ⟨c,rfl⟩ := L.class_onto t
    choose i hi using L.covered
    refine (Line.zero_class _).mpr ⟨fun a x => c.val a (i x) x,fun _ => hol_discrete _,?_⟩
    intro a b x ha hb
    exact eq_sub_iff_add_eq.mpr (c.2.2 _ _ _ _ ha hb (hi x))
  exact ⟨fun t u => (H t).trans (H u).symm⟩

omit [CompactSpace M] [T2Space M] in
theorem nonzero_discrete [Nonempty M] (L : Line A ι) : Nontrivial L.sections := by
  choose i hi using L.covered
  let f (a : ι) x := L.g a (i x) x
  have h a : Hol A (f a) (L.U a) := hol_discrete _
  have g a b x (ha : x ∈ L.U a) (hb : x ∈ L.U b) :
      f a x = L.g a b x * f b x := (L.cocycle a b (i x) x ha hb (hi x)).symm
  obtain ⟨x⟩ := ‹Nonempty M›
  refine ⟨L.makeSection f h g,0,fun e => ?_⟩
  have he := congrArg (fun s : L.sections => s.val (i x) x) e
  change (L.makeSection f h g).val (i x) x = 0 at he
  rw [Line.makeSection_apply (hi x)] at he
  exact L.nonzero (hi x) (hi x) he

theorem grow_discrete [Nonempty M] (a : Modelled A n) (T : Twist A ι) : T.Growing := by
  refine Eventually.of_forall fun k => ?_
  haveI := trivial_discrete (T.level k)
  haveI := nonzero_discrete (T.level k)
  haveI := Line.finite_sections a (T.level k)
  unfold Line.lowEuler
  rw [Module.finrank_zero_of_subsingleton (M := (T.level k).H1),Int.natCast_zero,sub_zero]
  exact_mod_cast (Module.finrank_pos (R := ℂ) (M := (T.level k).sections))

end Discrete

omit [CompactSpace M] [T2Space M] in
theorem Growing.nonzero (h : T.Growing) : ∀ᶠ k : ℕ in atTop,
    ∃ (s : (T.level k).sections) (i : ι) (x : M), x ∈ T.U i ∧ s.val i x ≠ 0 := by
  refine h.mono fun k hk => ?_
  unfold Line.lowEuler at hk
  haveI := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℂ (T.level k).sections by omega)
  obtain ⟨s,hs⟩ := exists_ne (0 : (T.level k).sections)
  refine ⟨s,?_⟩
  by_contra! h
  exact hs (Line.section_ext h)

end Twist

end
end ConjectureE.GeometricCohomology.Lefschetz.Cartan
