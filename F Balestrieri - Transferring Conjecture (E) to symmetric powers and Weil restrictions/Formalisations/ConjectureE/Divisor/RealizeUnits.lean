import ConjectureE.Divisor.FibrePowers

/-! # Realizing a rational unit on a test scheme -/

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

variable [IsIntegral X] {f : T ⟶ X} {a b : X.functionFieldˣ} {u v : Γ(T,⊤)ˣ}

def Realizes (f : T ⟶ X) (a : X.functionFieldˣ) (u : Γ(T,⊤)ˣ) : Prop :=
  ∀ t : T, ∃ w : (X.presheaf.stalk (f t))ˣ, atField _ w = a ∧
    T.presheaf.germ ⊤ t trivial u.val = f.stalkMap t w.val

theorem Realizes.regular (h : Realizes f a u) (t : T) : a ∈ Regular (f t) := by
  obtain ⟨w,e,_⟩ := h t
  exact ⟨w,e⟩

theorem Realizes.unique (h : Realizes f a u) (g : Realizes f a v) : u = v := by
  apply Units.ext
  apply TopCat.Presheaf.section_ext T.sheaf
  intro t _
  obtain ⟨w,e,hw⟩ := h t
  obtain ⟨z,e',hz⟩ := g t
  obtain rfl := unit_inj _ (e.trans e'.symm)
  exact hw.trans hz.symm

theorem Realizes.mul (h : Realizes f a u) (g : Realizes f b v) :
    Realizes f (a*b) (u*v) := by
  intro t
  obtain ⟨w,e,hw⟩ := h t
  obtain ⟨z,e',hz⟩ := g t
  exact ⟨w*z,by rw [map_mul,e,e'],by rw [Units.val_mul,Units.val_mul,map_mul,hw,hz,map_mul]⟩

theorem Realizes.pow (h : Realizes f a u) (n : ℕ) :
    Realizes f (a^n) (u^n) := by
  intro t
  obtain ⟨w,e,hw⟩ := h t
  exact ⟨w^n,by rw [map_pow,e],by rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
    map_pow,hw,map_pow]⟩

theorem Realizes.pull (h : Realizes f a u) (i : S ⟶ T) :
    Realizes (i ≫ f) a (Units.map i.appTop.hom.toMonoidHom u) := by
  intro t
  obtain ⟨w,e,hw⟩ := h (i t)
  refine ⟨w,e,?_⟩
  have E := i.germ_stalkMap_apply ⊤ t trivial u.val
  rw [hw] at E
  rw [Scheme.Hom.stalkMap_comp]
  exact E.symm

theorem form_germ {U : X.Opens} {x y : X} (hx : x ∈ U) (hy : y ∈ U) (r : Γ(X,U)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx r) =
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy r) := by
  let hx' : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  let hy' : genericPoint X ⤳ y := (genericPoint_spec X).specializes trivial
  exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
    ((X.presheaf.germ_stalkSpecializes hx hx').trans
      (X.presheaf.germ_stalkSpecializes hy hy').symm)) r

theorem realize (f : T ⟶ X) (ha : ∀ t, a ∈ Regular (f t)) :
    ∃ u, Realizes f a u := by
  choose w hw using ha
  choose U hu r hr using fun t => X.presheaf.exists_germ_eq (w t).val
  let V := fun t => f ⁻¹ᵁ U t
  let l := fun t => f.app (U t) (r t)
  have he (t y : T) (hy : y ∈ V t) :
      T.presheaf.germ (V t) y hy (l t) = f.stalkMap y (w y).val := by
    have H := form_germ (hu t) (show f y ∈ U t from hy) (r t)
    rw [hr] at H
    have E : X.presheaf.germ (U t) (f y) hy (r t) = (w y).val :=
      IsFractionRing.injective _ X.functionField (H.symm.trans (congrArg Units.val
        ((hw t).trans (hw y).symm)))
    exact (f.germ_stalkMap_apply (U t) y hy (r t)).symm.trans (congrArg (f.stalkMap y) E)
  have H : TopCat.Presheaf.IsCompatible T.presheaf V l := by
    intro i j
    apply TopCat.Presheaf.section_ext T.sheaf
    intro y hy
    erw [T.presheaf.germ_res_apply,T.presheaf.germ_res_apply,he,he]
  have hc : ⊤ ≤ iSup V := fun t _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨t,hu t⟩
  obtain ⟨u,h,_⟩ := T.sheaf.existsUnique_gluing' V ⊤ (fun _ => homOfLE le_top) hc l H
  have E (t : T) : T.presheaf.germ ⊤ t trivial u = f.stalkMap t (w t).val := by
    have hm : t ∈ V t := hu t
    erw [← T.presheaf.germ_res_apply (homOfLE (le_top : V t ≤ ⊤)) t hm,h,he]
  have hv : IsUnit u := by
    apply T.toLocallyRingedSpace.toRingedSpace.isUnit_of_isUnit_germ
    intro t _
    rw [E]
    exact (w t).isUnit.map (f.stalkMap t).hom
  exact ⟨hv.unit,fun t => ⟨w t,hw t,E t⟩⟩

end
end ConjectureE.Divisor
