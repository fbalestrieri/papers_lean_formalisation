import ConjectureE.SymmetricModels.CollisionArc
import ConjectureE.SymmetricModels.OrderSheet
import ConjectureE.SymmetricModels.Valuation

/-! # Inertia lifts a transposition to a sheet and fixes the diagonal fibre -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open Arcs
open scoped PowerSeries
namespace Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : X ⟶ space k} {s : V ⟶ space k}
  (D : Ordered p s ι)

namespace Crossing
variable {D} {t : space k ⟶ D.P} {σ : Equiv.Perm ι} (a : D.Crossing t σ)
    {o : V ⟶ Y} {f : T ⟶ Y} (C : Sheet (D.q ≫ o) f)
    {N : Scheme.{0}} {u : C.S ⟶ N} {v : N ⟶ D.P} (sq : IsPullback u C.g v D.j)

include a sq in
theorem lift [Etale v] (e : space k ⟶ N) (he : e ≫ v = t) :
    ∃ (y : space k⟦X⟧ ⟶ N) (m : space (SeriesField k) ⟶ C.S),
      y ≫ v = a.z ∧ orig k ≫ y = e ∧ m ≫ u = η k ≫ y ∧ m ≫ C.g = a.w := by
  haveI := henselian k
  obtain ⟨y,hy,hy'⟩ := Hensel.lift (R := k⟦X⟧) (F := k) PowerSeries.constantCoeff
    (fun c => ⟨PowerSeries.C c,PowerSeries.constantCoeff_C _⟩)
    v a.z e (by rw [he]; exact a.center.symm)
  have hc : (η k ≫ y) ≫ v = a.w ≫ D.j := by rw [Category.assoc,hy,a.generic]
  exact ⟨y,sq.lift _ _ hc,hy,hy',sq.lift_fst ..,sq.lift_snd ..⟩

variable [IsReduced D.U] [IsSeparated s] [Etale f] [IsFinite f] (r : Y ⟶ space k)
    [IsProper r] (ho : o ≫ r = s)

include a ho in
theorem inertia (m : space (SeriesField k) ⟶ C.S) (hm : m ≫ C.g = a.w) :
    flipGeneric k ≫ m ≫ C.t = m ≫ C.t := by
  have he : (m ≫ C.t) ≫ f = a.w ≫ D.q ≫ o := by
    rw [Category.assoc,C.comm,← Category.assoc,hm]
  refine trait_inertia r f (m ≫ C.t) (spec (algebraMap k k⟦X⟧)) ?_
    (PowerSeries.rescale (-1)) (turn k k).toAlgHom.toRingHom PowerSeries.constantCoeff
    (switch_over k) (RingHom.ext (fun b => (extend_val (sign k k) b).symm)) ?_ ?_
  · rw [← Category.assoc,he,Category.assoc,Category.assoc,ho,D.over,← Category.assoc a.w,
      a.generic,Category.assoc,a.above]
  · exact congrArg CommRingCat.Hom.hom (Spec.map_injective
      (show spec _ = spec _ from (spec_comp _ _).symm.trans (switch_orig k)))

  · rw [he,←Category.assoc,a.action,Category.assoc,←Category.assoc (D.action _),D.action_q]

include a ho sq in
theorem permute [IsAlgClosed k] [Etale v] [Surjective v] :
    ∃ b : C.S ⟶ C.S, b ≫ C.t = C.t ∧ b ≫ C.g = C.g ≫ D.action σ := by
  obtain ⟨e,he⟩ := Hensel.geometric_lift v t
  obtain ⟨-,m,-,-,-,hm⟩ := a.lift C sq e he
  refine C.permute (D.action σ) (by rw [← Category.assoc,D.action_q]) m
    (flipGeneric k ≫ m) ?_ ?_
  · rw [Category.assoc,a.inertia C r ho m hm]
  rw [Category.assoc,hm,a.action,← Category.assoc,hm]

include a ho sq in
theorem fixed [Etale v] [IsSeparated v] (b : C.S ⟶ C.S)
    (ht : b ≫ C.t = C.t) (hg : b ≫ C.g = C.g ≫ D.action σ)
    (B : N ⟶ N) (hu : u ≫ B = b ≫ u) (hv : B ≫ v = v ≫ D.reindex σ)
    (e : space k ⟶ N) (he : e ≫ v = t) : e ≫ B = e := by
  obtain ⟨y,m,hy,hy',hm,hm'⟩ := a.lift C sq e he
  have H : m ≫ b = flipGeneric k ≫ m := by
    apply C.ext
    · rw [Category.assoc,Category.assoc,ht,a.inertia C r ho m hm']
    rw [Category.assoc,Category.assoc,hg,← Category.assoc m,hm',a.action]
  have E : y ≫ B = switch k ≫ y := by
    apply trait_ext (K := SeriesField k) v
    · rw [Category.assoc,Category.assoc,hv,hy,a.move,← Category.assoc,hy]
    change η k ≫ y ≫ B = η k ≫ switch k ≫ y
    rw [←Category.assoc,←hm,Category.assoc,hu,←Category.assoc,H,Category.assoc,hm,
      ←Category.assoc,flip_generic,Category.assoc]
  rw [← hy',Category.assoc,E,← Category.assoc,switch_orig]

end Crossing

end Ordered
end
end ConjectureE.Symmetric
