import ConjectureE.BrauerGeometry.ProductTransfer
import ConjectureE.SymmetricModels.BaseChange
import ConjectureE.Adelic.TraceModulo

/-! # Compatibility of the ordered trace with field extension -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Symmetric
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Infinitesimal SheafLift SheafLift.RootTrace
variable {k L : Type} [Field k] [Field L] {X V U T Y Z S : Scheme.{0}} {n m : ℕ}

open Adelic ZeroCycle
namespace Ordered
variable {p : X ⟶ space k} {s : V ⟶ space k} {w : Y ⟶ space k}
    (D : Ordered p s (Fin m)) (E : FlatDiagram w p) (o : V ⟶ Y)

/-- The selected marks of a finite flat diagram, above the ordered configuration. -/
structure Markings where
  rank : ∀ x : V, E.left.finrank (o x) = m
  etale : Etale (pullback.snd E.left o)
  lift : Fin m → (D.U ⟶ E.source)
  left : ∀ i, lift i ≫ E.left = D.q ≫ o
  right : ∀ i, lift i ≫ E.right = D.j ≫ D.π i

variable {D E o}

theorem Markings.transfer (M : D.Markings E o) : D.Transfer E o :=
  D.transfer E o M.rank M.etale M.lift M.left M.right

variable (L : Type) [Field L] [Algebra k L] (ho : o ≫ w = s) [Nonempty (Fin m)]

abbrev change (D : Ordered p s (Fin m)) :
    Ordered (structureMap L p) (structureMap L s) (Fin m) :=
  Change.model (D := D) (IsPullback.of_hasPullback p (toBase k L))
    (IsPullback.of_hasPullback s (toBase k L))
    (IsPullback.of_hasPullback (D.j ≫ D.b) (toBase k L))
    (IsPullback.of_hasPullback D.b (toBase k L))

theorem change_q (D : Ordered p s (Fin m)) :
    (change L D).q = extendMap L (D.j ≫ D.b) s D.q D.over := by
  apply pullback.hom_ext
  · exact (Change.q_sq (D := D) (IsPullback.of_hasPullback p (toBase k L))
      (IsPullback.of_hasPullback s (toBase k L))
      (IsPullback.of_hasPullback (D.j ≫ D.b) (toBase k L))
      (IsPullback.of_hasPullback D.b (toBase k L))).w.symm.trans (extendMap_fst ..).symm
  have hq : (change L D).q ≫ structureMap L s = structureMap L (D.j ≫ D.b) :=
    (IsPullback.of_hasPullback s (toBase k L)).lift_snd ..
  exact hq.trans (extendMap_snd L _ _ _ D.over).symm

theorem change_coordinate (D : Ordered p s (Fin m)) (i : Fin m) :
    (change L D).j ≫ (change L D).π i =
      extendMap L (D.j ≫ D.b) p (D.j ≫ D.π i) (by rw [Category.assoc,D.product.over]) := by
  let A := IsPullback.of_hasPullback p (toBase k L)
  let C := IsPullback.of_hasPullback s (toBase k L)
  let H := IsPullback.of_hasPullback (D.j ≫ D.b) (toBase k L)
  let G := IsPullback.of_hasPullback D.b (toBase k L)
  apply pullback.hom_ext
  · have H₁ : (change L D).j ≫ projection L D.b = projection L (D.j ≫ D.b) ≫ D.j :=
      (Change.j_sq (D := D) A C H G).w.symm
    have H₂ : (change L D).π i ≫ projection L p = projection L D.b ≫ D.π i :=
      Change.proj (D := D) A C H G i
    change _ ≫ projection L p = _ ≫ projection L p
    rw [Category.assoc,H₂,← Category.assoc,H₁,Category.assoc,extendMap_fst]
  change _ ≫ structureMap L p = _ ≫ structureMap L p
  rw [Category.assoc,(change L D).product.over,← (change L D).over,
    change_q,extendMap_snd,extendMap_snd]

omit [Nonempty (Fin m)] in
theorem extended_etale (E : FlatDiagram w p) (h : Etale (pullback.snd E.left o)) :
    Etale (pullback.snd (E.extend L).left (extendMap L s w o ho)) := by
  let v := extendMap L s w o ho
  let g := (E.extend L).left
  let t := pullback.snd g v
  let a := pullback.fst g v ≫ projection L (E.left ≫ w)
  have H : IsPullback a t E.left (projection L s ≫ o) := by
    rw [← extendMap_fst L s w o ho]
    exact (IsPullback.of_hasPullback g v).paste_horiz
      (extendMap_square L (E.left ≫ w) w E.left rfl).flip
  let u := pullback.lift a (t ≫ projection L s) (H.w.trans (Category.assoc ..).symm)
  have h₁ : IsPullback u t (pullback.snd E.left o) (projection L s) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd ..) (IsPullback.of_hasPullback E.left o)
    rw [show u ≫ pullback.fst E.left o = a from pullback.lift_fst ..]
    exact H
  exact MorphismProperty.of_isPullback h₁ h

def Markings.extend (M : D.Markings E o) :
    (change L D).Markings (E.extend L) (extendMap L s w o ho) where
  rank x := by
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _
      (show IsPullback (projection L (E.left ≫ w)) (E.extend L).left E.left (projection L w)
        from (extendMap_square L (E.left ≫ w) w E.left rfl).flip),
      ← Scheme.Hom.comp_apply,extendMap_fst,Scheme.Hom.comp_apply]
    exact M.rank _
  etale := extended_etale L ho E M.etale
  lift i := extendMap L (D.j ≫ D.b) (E.left ≫ w) (M.lift i) (by
    rw [← Category.assoc,M.left,Category.assoc,ho,D.over])
  left i := by
    change extendMap _ _ _ _ _ ≫ extendMap L (E.left ≫ w) w E.left rfl = _
    rw [change_q,extendMap_comp,extendMap_comp]
    congr 1
    exact M.left i
  right i := by
    change extendMap _ _ _ _ _ ≫ extendMap L (E.left ≫ w) p E.right E.over = _
    rw [change_coordinate,extendMap_comp]
    congr 1
    exact M.right i

end Ordered

end
end ConjectureE.Symmetric
