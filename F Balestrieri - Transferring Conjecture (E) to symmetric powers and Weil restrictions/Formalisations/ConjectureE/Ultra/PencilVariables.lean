import ConjectureE.Ultra.PencilSlope

/-! # The change of coordinates from two points to line parameters -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Pencil
variable {F L : Type} [Field F] [Field L] [Algebra F L]

def changeTriple (u : F[X][X][X]) : F[X][X][X] →+* F[X][X][X] :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom (C.comp (C.comp C)) X) u) (C (C X))

theorem change_inj : Function.Injective (changeTriple (X * C (C X) + C X : F[X][X][X])) := by
  let f := changeTriple (X * C (C X) + C X : F[X][X][X])
  let g := changeTriple (C X - X * C (C X) : F[X][X][X])
  have he : g.comp f = RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun p => ?_) ?_
    · change ((g.comp f).comp C) p = (RingHom.id _ |>.comp C) p
      refine DFunLike.congr_fun (Polynomial.ringHom_ext (fun q => ?_) ?_) p
      · change (((g.comp f).comp C).comp C) q = ((RingHom.id _ |>.comp C).comp C) q
        refine DFunLike.congr_fun (Polynomial.ringHom_ext (fun a => ?_) ?_) q
        all_goals simp only [RingHom.comp_apply,f,g,changeTriple,coe_eval₂RingHom,eval₂_C,eval₂_X,
          RingHom.id_apply]
      · simp only [RingHom.comp_apply,f,g,changeTriple,coe_eval₂RingHom,eval₂_C,eval₂_X,
          eval₂_add,eval₂_mul,RingHom.id_apply]
        ring
    simp only [RingHom.comp_apply,f,g,changeTriple,coe_eval₂RingHom,eval₂_C,eval₂_X,
      RingHom.id_apply]
  exact Function.LeftInverse.injective (f := f) (g := g) fun t => DFunLike.congr_fun he t

def parameters (F : Type) [Field F] [Algebra F L] (x y : L) : F[X][X] →+* L[X] :=
  eval₂RingHom (mapRingHom (algebraMap F L)) (X * C y + C x)

theorem parameters_C (x y : L) (P : F[X]) :
    parameters F x y (C P) = P.map (algebraMap F L) := eval₂_C ..

theorem parameters_X (F : Type) [Field F] [Algebra F L] (x y : L) :
    parameters F x y X = X * C y + C x := eval₂_X ..

theorem triple_inj {x y : L} (h : Function.Injective (atPair F x y)) :
    Function.Injective (eval₂RingHom (parameters F x y) (C y)) := by
  let f := eval₂RingHom (parameters F x y) (C y)
  let g := (mapRingHom (atPair F x y).toRingHom).comp
    (changeTriple (X * C (C X) + C X : F[X][X][X]))
  have he : f = g := by
    refine Polynomial.ringHom_ext (fun p => ?_) ?_
    · change (f.comp C) p = (g.comp C) p
      refine DFunLike.congr_fun (Polynomial.ringHom_ext (fun q => ?_) ?_) p
      · change ((f.comp C).comp C) q = ((g.comp C).comp C) q
        refine DFunLike.congr_fun (Polynomial.ringHom_ext (fun a => ?_) ?_) q
        all_goals simp only [RingHom.comp_apply,f,g,changeTriple,coe_eval₂RingHom,eval₂_C,eval₂_X,
          parameters_C,coe_mapRingHom,Polynomial.map_C,Polynomial.map_X,AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,atPair_C,aeval_C]
      · simp only [RingHom.comp_apply,f,g,changeTriple,coe_eval₂RingHom,eval₂_C,eval₂_X,
          parameters_X,coe_mapRingHom,Polynomial.map_C,Polynomial.map_X,Polynomial.map_add,
          Polynomial.map_mul,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,atPair_C,atPair_X,aeval_X]
    simp only [RingHom.comp_apply,f,g,changeTriple,coe_eval₂RingHom,eval₂_X,
      coe_mapRingHom,Polynomial.map_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,atPair_C,aeval_X]
  change Function.Injective f
  rw [he]
  exact (Polynomial.map_injective (atPair F x y).toRingHom h).comp change_inj

theorem parameters_inj {x y : L} (h : Function.Injective (atPair F x y)) :
    Function.Injective (parameters F x y) := by
  intro p q e
  apply Polynomial.C_injective
  apply triple_inj h
  change eval₂ _ _ (C p) = eval₂ _ _ (C q)
  rw [eval₂_C,eval₂_C,e]

end Pencil
end
end ConjectureE.Ultra
