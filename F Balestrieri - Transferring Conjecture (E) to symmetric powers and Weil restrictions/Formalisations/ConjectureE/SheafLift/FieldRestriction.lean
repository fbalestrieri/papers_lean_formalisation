import ConjectureE.SheafLift.FieldDefects

/-! # Base change and inflation for finite Galois factor sets -/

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

variable {k K l L : Type} [Field k] [Field K] [Field l] [Field L]
    [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    [Algebra l L] [FiniteDimensional l L] [IsGalois l L]

theorem HasDefect.reindex {X : Scheme.{0}} {A : Ab X} {U : X.Etale}
    {G H : Type} [Group G] [Group H] {r : G → (U ⟶ U)}
    {z : Sec (two A) U} {c : G → G → Sec A U}
    (h : HasDefect A r z c) (φ : H →* G) :
    HasDefect A (r ∘ φ) z (fun g j => c (φ g) (φ j)) := by
  have E := h.restrict (𝟙 U) φ (r ∘ φ) (by intro g; simp)
  simp_rw [res_id] at E
  exact E

theorem HasDefect.difference {X : Scheme.{0}} {A : Ab X} {U : X.Etale}
    {G : Type} [Group G] {r : G → (U ⟶ U)}
    {x y : Sec (two A) U} {c d : G → G → Sec A U}
    (h : HasDefect A r x c) (k : HasDefect A r y d) :
    HasDefect A r (x-y) (fun g j => c g j - d g j) := by
  obtain ⟨u,b,hu,hb,e⟩ := h
  obtain ⟨v,a,hv,ha,f⟩ := k
  refine ⟨u-v,fun g => b g - a g,by rw [map_sub,hu,hv],fun g => ?_,fun g j => ?_⟩
  · rw [map_sub,hb,ha,map_sub]; abel
  rw [map_sub,e,f,map_sub,sub_sub_sub_comm,add_sub_add_comm]

theorem FieldDefect.baseChange {a : FieldH2 k} {c : Gal(K/k) → Gal(K/k) → Kˣ}
    (h : FieldDefect a c) (f : k →+* l) (i : K →+* L) (φ : Gal(L/l) →* Gal(K/k))
    (hi : ∀ x, i (algebraMap k K x) = algebraMap l L (f x))
    (e : ∀ g x, i (φ g x) = g (i x)) :
    FieldDefect (cohomologicalPullback (spec f) 2 a)
      (fun g j => Units.map i.toMonoidHom (c (φ g) (φ j))) := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨b,rfl⟩ := (sections (two (gm k))).surjective x
  rw [sections_apply,res_value] at hx
  have sq : spec i ≫ (test k K).hom = (test l L).hom ≫ spec f := by
    change _ ≫ spec (algebraMap k K) = spec (algebraMap l L) ≫ _
    rw [spec_comp,spec_comp]
    exact congrArg spec (RingHom.ext hi)
  have he (g : Gal(L/l)) : spec i ≫ (onField k K (φ g)).left =
      (onField l L g).left ≫ spec i := by
    change _ ≫ spec (φ g).toAlgHom.toRingHom = spec g.toAlgHom.toRingHom ≫ _
    rw [spec_comp,spec_comp]
    exact congrArg spec (RingHom.ext (e g))
  have hd := (hx.reindex φ).atPoint (spec f) (inverseImageUnits _) (spec i)
    sq (onField l L) he
  refine ⟨value (representative (spec f) b) _,?_,?_⟩
  · rw [cohom_value,cohom,AddEquiv.symm_apply_apply,pull_class]
  rw [res_value]
  simp_rw [pull_unit] at hd
  exact hd

theorem FieldDefect.div {a b : FieldH2 k} {c d : Gal(K/k) → Gal(K/k) → Kˣ}
    (h : FieldDefect a c) (h' : FieldDefect b d) :
    FieldDefect (a-b) (fun g j => c g j / d g j) := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨y,rfl,hy⟩ := h'
  refine ⟨x-y,map_sub (cohomMap _) x y,?_⟩
  simp_rw [map_sub,unit_div]
  exact hx.difference hy

theorem FieldDefect.eq_iff {a b : FieldH2 k} {c d : Gal(K/k) → Gal(K/k) → Kˣ}
    (h : FieldDefect a c) (h' : FieldDefect b d) :
    a = b ↔ Tsen.Split (fun g j => c g j / d g j) :=
  sub_eq_zero.symm.trans (h.div h').zero_iff

end
end ConjectureE.SheafLift
