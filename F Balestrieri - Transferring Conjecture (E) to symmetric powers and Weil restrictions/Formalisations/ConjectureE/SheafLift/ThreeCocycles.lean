import ConjectureE.SheafLift.RelativeCocycles

/-! # Three-cocycles on étale torsors -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {A B : Ab X} {U T : X.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)} {i : T ⟶ U}

def delta (r : G → (T ⟶ T)) (b : G → G → Sec A T) (g h l : G) :=
  res A (r g) (b h l) + b g (h*l) - (b g h + b (g*h) l)

def Cycle (r : G → (T ⟶ T)) (c : G → G → G → Sec A T) : Prop :=
  ∀ s g h l, res A (r s) (c g h l) + c s (g*h) l + c s g h =
    c (s*g) h l + c s g (h*l)

theorem cycle_delta (t : Torsor i r) (b : G → G → Sec A T) : Cycle r (delta r b) := by
  intro s g h l
  simp only [delta,map_sub,map_add,res_comp,← t.mul,mul_assoc]
  abel

theorem delta_boundary (t : Torsor i r) (a : G → Sec A T) (g h l : G) :
    delta r (coboundary r a) g h l = 0 := by
  rw [delta,cocycle_coboundary t,sub_self]

theorem delta_sub (b c : G → G → Sec A T) (g h l : G) :
    delta r (fun x y => b x y - c x y) g h l = delta r b g h l - delta r c g h l := by
  simp only [delta,map_sub]
  abel

theorem delta_map (m : A ⟶ B) (b : G → G → Sec A T) (g h l : G) :
    atTest m T (delta r b g h l) =
      delta r (fun x y => atTest m T (b x y)) g h l := by
  simp only [delta,map_sub,map_add,natural]

theorem solve_three (t : Torsor i r) [Injective A] (c : G → G → G → Sec A T)
    (hc : Cycle r c) : ∃ b : G → G → Sec A T, ∀ g h l, delta r b g h l = c g h l := by
  obtain ⟨b,s,hs,hb⟩ := t.bases
  let a (V : X.Etale) (x : V ⟶ T) (g h : G) := res A (b V x) (c (s V x) g h)
  have diff (V : X.Etale) (x : V ⟶ T) (g h l : G) :
      a V (x ≫ r g) h l + a V x g (h*l) - (a V x g h + a V x (g*h) l) =
        res A x (c g h l) := by
    cases isEmpty_or_nonempty V.left with
    | inl he => exact eq_empty _ _
    | inr ne =>
      have e : s V (x ≫ r g) = s V x * g := by
        apply t.free ne (b V x)
        have hh := hs V (x ≫ r g)
        rw [hb] at hh
        rw [hh,t.mul,← Category.assoc,hs]
      unfold a
      rw [hb,e,← map_add,← hc,map_add,map_add,res_comp,hs]
      abel
  haveI := injective_underlying A
  let m (V : X.Etaleᵒᵖ) : (freeEdges T (G × G)).obj V →+ A.obj.obj V :=
    FreeAbelianGroup.lift fun x : (V.unop ⟶ T) × G × G => a V.unop x.1 x.2.1 x.2.2
  have hm (V : X.Etale) (x : V ⟶ T) (g h : G) :
      m (op V) (FreeAbelianGroup.of (x,g,h)) = a V x g h :=
    FreeAbelianGroup.lift_apply_of _ _
  obtain ⟨d,hd⟩ := natural_extension (P := freeEdges T (G × G)) (I := A.obj) m
  let q (g h : G) := d.app (op T) (FreeAbelianGroup.of (𝟙 T,g,h))
  have he (V : X.Etale) (x : V ⟶ T) (g h : G) :
      res A x (q g h) = d.app (op V) (FreeAbelianGroup.of (x,g,h)) := by
    change A.obj.map x.op (d.app (op T) _) = _
    rw [← NatTrans.naturality_apply]
    have eq : (freeEdges T (G × G)).map x.op (FreeAbelianGroup.of (𝟙 T,g,h)) =
        FreeAbelianGroup.of (x,g,h) := by
      change FreeAbelianGroup.map (fun v : (T ⟶ T) × G × G => (x ≫ v.1,v.2)) _ = _
      rw [free_map,Category.comp_id]
    rw [eq]
  refine ⟨q,fun g h l => ?_⟩
  have H := diff T (𝟙 T) g h l
  rw [Category.id_comp,res_id] at H
  rw [delta,he]
  unfold q
  rw [← map_add,← map_add,← map_sub,hd]
  · rw [map_sub,map_add,map_add,hm,hm,hm,hm]
    exact H
  intro V f
  change FreeAbelianGroup.lift (fun x : (V.unop ⟶ T) × G × G => a V.unop x.1 x.2.1 x.2.2)
      (FreeAbelianGroup.map (fun v : (T ⟶ T) × G × G => (f.unop ≫ v.1,v.2)) _) = _
  simp only [map_sub,map_add,free_map,FreeAbelianGroup.lift_apply_of,Category.comp_id,hm]
  rw [diff]
  simpa only [map_sub,map_add] using congrArg (res A f.unop) H.symm

end
end ConjectureE.SheafLift.Third
