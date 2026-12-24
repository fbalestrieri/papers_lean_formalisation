import ConjectureE.SheafLift.DefectPullback

/-! # Maps between the first three terms of étale resolutions -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y Z' : Scheme.{0}} {A : Ab X} {B : Ab Y} {C : Ab Z'} {T U : X.Etale}
    {V W : Y.Etale} {S : Z'.Etale}

structure ChainMap (A : Ab X) (T : X.Etale) (B : Ab Y) (V : Y.Etale) where
  coeff : Sec A T →+ Sec B V
  zero : Sec (mid A) T →+ Sec (mid B) V
  first : Sec (one A) T →+ Sec (one B) V
  second : Sec (two A) T →+ Sec (two B) V
  inc (x) : zero (atTest (Injective.ι A) T x) = atTest (Injective.ι B) V (coeff x)
  step_comm (x) : first (atTest (step A) T x) = atTest (step B) V (zero x)
  last_comm (x) : second (atTest (last A) T x) = atTest (last B) V (first x)

namespace ChainMap
variable (f : ChainMap A T B V)

def comp (g : ChainMap B V C S) (f : ChainMap A T B V) : ChainMap A T C S where
  coeff := g.coeff.comp f.coeff
  zero := g.zero.comp f.zero
  first := g.first.comp f.first
  second := g.second.comp f.second
  inc x := by simp only [AddMonoidHom.comp_apply,f.inc,g.inc]
  step_comm x := by simp only [AddMonoidHom.comp_apply,f.step_comm,g.step_comm]
  last_comm x := by simp only [AddMonoidHom.comp_apply,f.last_comm,g.last_comm]

def restrict (A : Ab X) (i : T ⟶ U) : ChainMap A U A T where
  coeff := res A i
  zero := res (mid A) i
  first := res (one A) i
  second := res (two A) i
  inc _ := (natural _ _ _).symm
  step_comm _ := (natural _ _ _).symm
  last_comm _ := (natural _ _ _).symm

theorem hits (surj : Function.Surjective f.coeff) {s : Sec (one A) T}
    (b : Sec (mid B) V) (hb : atTest (step B) _ b = f.first s)
    (hs : ∃ c, atTest (step A) _ c = s) :
    ∃ c, atTest (step A) _ c = s ∧ f.zero c = b := by
  obtain ⟨c,rfl⟩ := hs
  obtain ⟨x,hx⟩ := step_exact B (b - f.zero c) (by rw [map_sub,hb,f.step_comm,sub_self])
  obtain ⟨a,rfl⟩ := surj x
  exact ⟨c + atTest (Injective.ι A) _ a,by rw [map_add,step_zero,add_zero],
    by rw [map_add,f.inc,hx,add_sub_cancel]⟩

theorem joint_injective (inj : Function.Injective f.coeff) {x y : Sec (mid A) T}
    (hs : atTest (step A) _ x = atTest (step A) _ y) (hf : f.zero x = f.zero y) : x = y := by
  obtain ⟨u,hu⟩ := step_exact A (x-y) (by rw [map_sub,hs,sub_self])
  have he : f.coeff u = 0 := by
    apply atTest_injective (Injective.ι B) V
    rw [← f.inc,hu,map_sub,hf,sub_self,map_zero]
  have h : u = 0 := inj (he.trans (map_zero _).symm)
  exact sub_eq_zero.mp (hu.symm.trans (h ▸ map_zero _ : atTest (Injective.ι A) T u = 0))

theorem lifts {x : Sec (two A) T} (h : Lifts A x) : Lifts B (f.second x) := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨_,(f.last_comm y).symm⟩

attribute [local instance] inverse_additive inverse_left

def fromPull (p : Y ⟶ X) (u : (etaleInverseImage p).obj A ⟶ B) (i : V.left ⟶ T.left)
    (hi : i ≫ T.hom = V.hom ≫ p) : ChainMap A T B V where
  coeff := pull p u i hi
  zero := pull p (mapMid _ u) i hi
  first := pull p (mapMid _ (mapNext _ u)) i hi
  second := pull p (mapNext _ (mapNext _ u)) i hi
  inc := pull_map p u _ _ _ (mapMid_comm _ u) i hi
  step_comm := pull_map p _ _ _ _ (mapStep p u) i hi
  last_comm := pull_map p _ _ _ _ (mapNext_comm _ (mapNext _ u)) i hi

structure Square (f : ChainMap A T B V) (g : ChainMap A U B W)
    (a : T ⟶ U) (b : V ⟶ W) : Prop where
  coeff (x) : f.coeff (res A a x) = res B b (g.coeff x)
  zero (x) : f.zero (res (mid A) a x) = res (mid B) b (g.zero x)
  first (x) : f.first (res (one A) a x) = res (one B) b (g.first x)
  second (x) : f.second (res (two A) a x) = res (two B) b (g.second x)

theorem square (p : Y ⟶ X) (u : (etaleInverseImage p).obj A ⟶ B)
    (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ p)
    (j : W.left ⟶ U.left) (hj : j ≫ U.hom = W.hom ≫ p)
    (a : T ⟶ U) (b : V ⟶ W) (e : i ≫ a.left = b.left ≫ j) :
    Square (fromPull p u i hi) (fromPull p u j hj) a b where
  coeff := pull_nat p _ _ _ _ _ _ _ e
  zero := pull_nat p _ _ _ _ _ _ _ e
  first := pull_nat p _ _ _ _ _ _ _ e
  second := pull_nat p _ _ _ _ _ _ _ e

end ChainMap

end
end ConjectureE.SheafLift
