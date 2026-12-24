import ConjectureE.SheafLift.ResolutionMaps
import ConjectureE.SheafLift.InjectiveCocycles

/-! # Cancelling the relative obstruction on a Galois cover -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y : Scheme.{0}} {A : Ab X} {B : Ab Y} {T U : X.Etale} {V W : Y.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)} {s : G → (V ⟶ V)} {i : T ⟶ U} {j : V ⟶ W}

def coboundary (r : G → (T ⟶ T)) (a : G → Sec A T) (g h : G) :=
  a g + res A (r g) (a h) - a (g*h)

theorem cocycle_coboundary (t : Torsor i r) (a : G → Sec A T) (g h l : G) :
    res A (r g) (coboundary r a h l) + coboundary r a g (h*l) =
      coboundary r a g h + coboundary r a (g*h) l := by
  unfold coboundary
  rw [map_sub,map_add,res_comp,t.mul,mul_assoc]
  abel

theorem relative_coboundary (t : Torsor i r) (v : Torsor j s) (f : ChainMap A T B V)
    (hf : Function.Bijective f.coeff) (sq : ∀ g, f.Square f (r g) (s g))
    (a : G → Sec (one A) T) (y : Sec (one B) V)
    (ha : ∀ g h, ∃ c, atTest (step A) _ c = coboundary r a g h)
    (hb : ∀ g, ∃ b, atTest (step B) _ b = f.first (a g) - (res (one B) (s g) y - y)) :
    ∃ (u : Sec (one A) T) (w : Sec (mid B) V),
      (∀ g, atTest (last A) _ (res (one A) (r g) u - u) = atTest (last A) _ (a g)) ∧
      ∀ g, res (one B) (s g) (y - f.first u + atTest (step B) _ w) =
        y - f.first u + atTest (step B) _ w := by
  choose b h using hb
  have eq (g l : G) : atTest (step B) V (coboundary s b g l) =
      f.first (coboundary r a g l) := by
    unfold coboundary
    rw [map_sub,map_add,natural,h,h,h,map_sub,map_sub,res_comp,v.mul,map_sub,map_add,(sq g).first]
    abel
  choose c hc he using fun g l => f.hits hf.2 _ (eq g l) (ha g l)
  have cy (g l m : G) : res (mid A) (r g) (c l m) + c g (l*m) = c g l + c (g*l) m := by
    apply f.joint_injective hf.1
    · rw [map_add,natural,hc,hc,map_add,hc,hc]
      exact cocycle_coboundary t a g l m
    · rw [map_add,(sq g).zero,he,he,map_add,he,he]
      exact cocycle_coboundary v b g l m
  obtain ⟨d,hd⟩ := t.solve_two c cy
  have h₁ (g l : G) : a (g*l) - atTest (step A) T (d (g*l)) =
      (a g - atTest (step A) T (d g)) +
        res (one A) (r g) (a l - atTest (step A) T (d l)) := by
    have H := hc g l
    rw [← hd,map_sub,map_add,natural,coboundary] at H
    rw [map_sub]
    abel_nf at H ⊢
    grind
  have h₂ (g l : G) : b (g*l) - f.zero (d (g*l)) = b g - f.zero (d g) +
      res (mid B) (s g) (b l - f.zero (d l)) := by
    have H := he g l
    rw [← hd,map_sub,map_add,(sq g).zero,coboundary] at H
    rw [map_sub]
    abel_nf at H ⊢
    grind
  obtain ⟨u,hu⟩ := t.solve_one (fun g => a g - atTest (step A) T (d g)) h₁
  obtain ⟨w,hw⟩ := v.solve_one (fun g => b g - f.zero (d g)) h₂
  refine ⟨u,w,fun g => by rw [hu,map_sub,last_zero,sub_zero],fun g => ?_⟩
  have h₃ := congrArg f.first (hu g)
  rw [map_sub,(sq g).first,map_sub,f.step_comm] at h₃
  have h₄ := congrArg (atTest (step B) V) (hw g)
  rw [map_sub,natural,map_sub,h] at h₄
  rw [map_add,map_sub,sub_eq_iff_eq_add.mp h₃,sub_eq_iff_eq_add.mp h₄]
  abel

/-- The arithmetic class on the member descends from the ambient variety
once the relative degree-one obstructions vanish on a common torsor. -/
theorem relative_descent (t : Torsor i r) (v : Torsor j s) (f : ChainMap A T B V)
    (F : ChainMap A U B W) (hF : f.Square F i j)
    (hf : Function.Bijective f.coeff) (sq : ∀ g, f.Square f (r g) (s g))
    (z : Sec (two A) T) (x : Sec (two B) W)
    (a : G → Sec (one A) T) (y : Sec (one B) V)
    (hz : ∀ g, atTest (last A) _ (a g) = res (two A) (r g) z - z)
    (hy : atTest (last B) _ y = f.second z - res (two B) j x)
    (ha : ∀ g h, ∃ c, atTest (step A) _ c = coboundary r a g h)
    (hb : ∀ g, ∃ b, atTest (step B) _ b = f.first (a g) - (res (one B) (s g) y - y)) :
    ∃ Z : Sec (two A) U, Lifts B (F.second Z - x) := by
  obtain ⟨u,w,hu,hw⟩ := relative_coboundary t v f hf sq a y ha hb
  obtain ⟨Z,hZ⟩ := t.fixed (z - atTest (last A) _ u) (by
    intro g
    have H := hu g
    rw [map_sub,natural,hz] at H
    rw [map_sub,sub_eq_iff_eq_add.mp H]
    abel)
  obtain ⟨Y,hY⟩ := v.fixed _ hw
  haveI := v.surj
  refine ⟨Z,Y,res_injective _ j ?_⟩
  rw [← natural,hY,map_add,last_zero,add_zero,map_sub,hy,← f.last_comm,
    map_sub,← hF.second,hZ,map_sub]
  abel

end
end ConjectureE.SheafLift
