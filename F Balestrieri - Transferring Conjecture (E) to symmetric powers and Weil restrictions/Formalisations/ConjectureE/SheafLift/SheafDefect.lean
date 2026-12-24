import ConjectureE.SheafLift.PullRepresentatives
import ConjectureE.SheafLift.InjectiveSections

/-! # The two-cocycle of a locally lifted class -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {A : Ab X} {U T : X.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)}

abbrev one (A : Ab X) := mid (nextObj A)
abbrev two (A : Ab X) := nextObj (nextObj A)
abbrev last (A : Ab X) := proj (nextObj A)

def Lifts (A : Ab X) (z : Sec (two A) T) : Prop :=
  ∃ y : Sec (one A) T, atTest (last A) T y = z

def HasDefect (A : Ab X) (r : G → (T ⟶ T)) (z : Sec (two A) T)
    (c : G → G → Sec A T) : Prop :=
  ∃ (y : Sec (one A) T) (b : G → Sec (mid A) T),
    atTest (last A) T y = z ∧
    (∀ g, atTest (step A) T (b g) = res (one A) (r g) y - y) ∧
    ∀ g h, atTest (Injective.ι A) T (c g h) = b g + res (mid A) (r g) (b h) - b (g*h)

theorem step_zero (A : Ab X) (x : Sec A T) :
    atTest (step A) T (atTest (Injective.ι A) T x) = 0 := by
  rw [step_apply,proj_zero,map_zero]

theorem last_zero (A : Ab X) (x : Sec (mid A) T) :
    atTest (last A) T (atTest (step A) T x) = 0 :=
  proj_zero (nextObj A) T _

theorem step_exact (A : Ab X) (x : Sec (mid A) T) (h : atTest (step A) T x = 0) :
    ∃ a : Sec A T, atTest (Injective.ι A) T a = x := by
  apply exact_at
  apply atTest_injective (Injective.ι (nextObj A)) T
  rw [map_zero]
  exact h

theorem has_defect (rm : ∀ g h, r (g*h) = r g ≫ r h) {z : Sec (two A) T}
    (y : Sec (one A) T) (hy : atTest (last A) T y = z)
    (hb : ∀ g, ∃ a : Sec (mid A) T, atTest (step A) T a = res (one A) (r g) y - y) :
    ∃ c, HasDefect A r z c := by
  choose b h using hb
  have ex (g t : G) : atTest (step A) T (b g + res (mid A) (r g) (b t) - b (g*t)) = 0 := by
    rw [map_sub,map_add,natural,h,h,h,map_sub,res_comp,rm]
    abel
  choose c hc using fun g t => step_exact A _ (ex g t)
  exact ⟨c,y,b,hy,h,hc⟩

theorem has_defect_of_lift (rm : ∀ g h, r (g*h) = r g ≫ r h) {z : Sec (two A) T}
    (hz : ∀ g, res (two A) (r g) z = z) (hl : Lifts A z)
    (hs : Function.Surjective (atTest (proj A) T)) :
    ∃ c, HasDefect A r z c := by
  obtain ⟨y,rfl⟩ := hl
  apply has_defect rm y rfl
  intro g
  obtain ⟨x,hx⟩ := exact_at (nextObj A) T (res (one A) (r g) y - y)
    (by rw [map_sub,natural]; exact sub_eq_zero.mpr (hz g))
  obtain ⟨b,rfl⟩ := hs x
  exact ⟨b,hx⟩

variable {z z' : Sec (two A) T} {c : G → G → Sec A T}

theorem HasDefect.cocycle (d : HasDefect A r z c) (rm : ∀ g h, r (g*h) = r g ≫ r h)
    (g h t : G) :
    res A (r g) (c h t) + c g (h*t) = c g h + c (g*h) t := by
  obtain ⟨y,b,_,_,e⟩ := d
  apply atTest_injective (Injective.ι A) T
  rw [map_add,map_add,natural,e,e,e,e,map_sub,map_add,res_comp,rm,mul_assoc]
  abel

theorem HasDefect.sub (d : HasDefect A r z c) (d' : HasDefect A r z' c) :
    HasDefect A r (z-z') 0 := by
  obtain ⟨y,b,hy,hb,e⟩ := d
  obtain ⟨y',b',hy',hb',e'⟩ := d'
  refine ⟨y-y',fun g => b g - b' g,by rw [map_sub,hy,hy'],fun g => ?_,fun g h => ?_⟩
  · rw [map_sub,hb,hb',map_sub]; abel
  change atTest (Injective.ι A) T 0 = _
  rw [map_zero,map_sub]
  refine Eq.trans (sub_eq_zero.mpr ((e g h).symm.trans (e' g h))).symm ?_
  rw [sub_sub_sub_comm,add_sub_add_comm]

theorem HasDefect.kill (d : HasDefect A r z c)
    (a : G → Sec A T) (ha : ∀ g h, a g + res A (r g) (a h) - a (g*h) = c g h) :
    HasDefect A r z 0 := by
  obtain ⟨y,b,hy,hb,e⟩ := d
  refine ⟨y,fun g => b g - atTest (Injective.ι A) T (a g),hy,fun g => ?_,fun g h => ?_⟩
  · rw [map_sub,step_zero,sub_zero,hb]
  change atTest (Injective.ι A) T 0 = _
  rw [map_zero,map_sub,← natural,sub_add_sub_comm,sub_sub_sub_comm,
    ← map_add,← map_sub,ha,e,sub_self]

theorem HasDefect.invariant (d : HasDefect A r z 0)
    (r₁ : r 1 = 𝟙 T) (rm : ∀ g h, r (g*h) = r g ≫ r h)
    (free : ∀ {V : X.Etale} (x : V ⟶ T) g h, x ≫ r g = x ≫ r h →
      ∀ a b : Sec (mid A) T, g = h ∨ res (mid A) x a = res (mid A) x b) :
    ∃ y : Sec (one A) T, atTest (last A) T y = z ∧ ∀ g, res (one A) (r g) y = y := by
  obtain ⟨y,b,hy,hb,e⟩ := d
  haveI := injective_underlying (mid A)
  obtain ⟨t,ht⟩ := solve (I := (mid A).obj) r r₁ rm b (fun g h =>
    (sub_eq_zero.mp ((e g h).symm.trans (map_zero (atTest (Injective.ι A) T)))).symm)
    (fun V x g h he => by
      rcases free x g h he (b g) (b h) with rfl | eq
      · rfl
      exact eq)
  refine ⟨y - atTest (step A) T t,by rw [map_sub,last_zero,sub_zero,hy],fun g => ?_⟩
  have he := hb g
  specialize ht g
  change res (mid A) (r g) t - t = _ at ht
  rw [← ht,map_sub,natural] at he
  rw [map_sub,sub_eq_sub_iff_sub_eq_sub,he]

end
end ConjectureE.SheafLift
