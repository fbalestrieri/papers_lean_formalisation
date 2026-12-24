import ConjectureE.ComparisonTheory.TransferOtherSheets

/-! # Effacement at a closed point of a split fibre -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace Transfer

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement Godement.System ConjectureE.ComparisonTheory
open Lefschetz.Analytic

open ConjectureE.EtaleScheme Node Node.Cohomology

variable (f : Y ⟶ X) [IsFinite f] (j : S ⟶ X) [IsOpenImmersion j]
    [Etale (pullback.snd f j)] (p : X ⟶ Spec CField)
    [AlgebraicGeometry.IsIntegral X] [Smooth p]

theorem point_above [QuasiCompact (j ≫ p)] (y : Pt (f ≫ p))
    (hy : f (support y) ∈ Set.range j) :
    ∃ (D : EtaleScheme.Cover S) (_ : AlgebraicGeometry.IsIntegral D.X)
      (_ : (restricted f j).Splits D.p) (z : Pt (D.p ≫ j ≫ p))
      (a : Sheets f j D), branches f j D a (support z) = support y := by
  let x := pointsAtMap f p (RingHom.id ℂ) y
  have hx : x ∈ Set.range (overMap j (p := p) rfl) := by
    rw [open_range j p]
    exact hy
  obtain ⟨v,hv⟩ := hx
  haveI : Nonempty S := ⟨support v⟩
  haveI := isIntegral_of_isOpenImmersion j
  obtain ⟨D,hD,h⟩ := (restricted f j).splitting_cover (j ≫ p) (morphism v)
  obtain ⟨d⟩ := D.nonempty (morphism v)
  let z : Pt (D.p ≫ j ≫ p) := ⟨d.val,by
    change d.val ≫ D.p ≫ j ≫ p = _
    rw [← Category.assoc,d.property]
    exact v.property⟩
  have he : x = overMap (D.p ≫ j) (Category.assoc ..) z := by
    rw [← hv]
    apply Subtype.ext
    change morphism v ≫ j = d.val ≫ D.p ≫ j
    rw [← Category.assoc,d.property]
  obtain ⟨a,ha⟩ := evaluated_surjective f j p D h z ⟨y,he⟩
  refine ⟨D,hD,h,z,a,?_⟩
  exact congrArg (fun u => support u.val) ha

theorem closed_point [QuasiCompact (j ≫ p)] [IsAffine X] [ContractibleSpace (Pt p)]
    [Smooth (f ≫ p)] {K : Type} [CommRing K] {W : Scheme.{0}} (w : W ⟶ Y)
    [Etale w] (s : Singular (points (f ≫ p)) K k) (hk : 0 < k)
    (hs : restrict (analyticMap w (p := f ≫ p) rfl) K k s = 0)
    (x : Y) (hx : IsClosed ({x} : Set Y)) (hj : f x ∈ Set.range j)
    (hw : ∀ z, f z = f x → z ≠ x → z ∈ Set.range w) :
    ∃ (T : Scheme.{0}) (v : T ⟶ Y) (_ : Etale v) (_ : IsAffine T),
      x ∈ Set.range v ∧ restrict (analyticMap v (p := f ≫ p) rfl) K k s = 0 := by
  obtain ⟨y,hy,hy'⟩ := point_in (f ≫ p) hx.isLocallyClosed (Set.singleton_nonempty x)
  let y' : Pt (f ≫ p) := ⟨y,hy⟩
  have he : support y' = x := hy'
  obtain ⟨D,hD,h,z,a,ha⟩ := point_above f j p y' (by rw [he]; exact hj)
  have ha' := ha.trans he
  haveI : Nonempty S := ⟨D.p (support z)⟩
  rw [← ha']
  refine refine_kill f j p D h z a w s hk hs ?_
  intro i hi
  refine hw _ ?_ (fun h => support_distinct f j p D z hi (h.trans ha'.symm))
  rw [← ha']
  exact congrArg (fun m => m (support z))
    ((branches_over f j D i).trans (branches_over f j D a).symm)

end Transfer

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
