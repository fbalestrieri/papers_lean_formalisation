import ConjectureE.SymmetricModels.OneAction
import ConjectureE.SymmetricModels.Ordered

/-! # Lifting a transposition to a pointed arc in the ordered product -/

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

abbrev η (k : Type) [Field k] : space (SeriesField k) ⟶ space k⟦X⟧ := spec (algebraMap k⟦X⟧ (SeriesField k))
abbrev orig (k : Type) [Field k] : space k ⟶ space k⟦X⟧ := spec (PowerSeries.constantCoeff (R := k))
abbrev switch (k : Type) [Field k] : space k⟦X⟧ ⟶ space k⟦X⟧ := spec (PowerSeries.rescale (-1 : k))
abbrev flipGeneric (k : Type) [Field k] : space (SeriesField k) ⟶ space (SeriesField k) := spec (turn k k).toAlgHom.toRingHom

theorem flip_generic (k : Type) [Field k] :
    flipGeneric k ≫ η k = η k ≫ switch k := generic_change (sign k k)

theorem switch_orig (k : Type) [Field k] : orig k ≫ switch k = orig k := by
  unfold orig switch
  rw [spec_comp]
  apply congrArg spec
  apply RingHom.ext
  intro a
  change PowerSeries.constantCoeff (PowerSeries.rescale (-1) a) = _
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_rescale,pow_zero,one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem switch_over (k : Type) [Field k] : switch k ≫ spec (algebraMap k k⟦X⟧) =
    spec (algebraMap k k⟦X⟧) := by
  unfold switch
  rw [spec_comp]
  exact congrArg spec (RingHom.ext (fun a => (sign k k).commutes a))

structure Crossing (t : space k ⟶ D.P) (σ : Equiv.Perm ι) where
  z : space k⟦X⟧ ⟶ D.P
  w : space (SeriesField k) ⟶ D.U
  above : z ≫ D.b = spec (algebraMap k k⟦X⟧)
  center : orig k ≫ z = t
  generic : w ≫ D.j = η k ≫ z
  move : switch k ≫ z = z ≫ D.reindex σ

theorem Crossing.action {D : Ordered p s ι} {t : space k ⟶ D.P}
    {σ : Equiv.Perm ι} (a : D.Crossing t σ) :
    flipGeneric k ≫ a.w = a.w ≫ D.action σ := by
  apply (cancel_mono D.j).mp
  rw [Category.assoc,Category.assoc,D.action_j,← Category.assoc a.w,a.generic,
    ← Category.assoc,flip_generic,Category.assoc,a.move,Category.assoc]

theorem crossing [Smooth p] [AlgebraicGeometry.IsIntegral X] [Nontrivial X] [CharZero k]
    {x : space k ⟶ X} {t : space k ⟶ D.P}
    (hx : x ≫ p = 𝟙 _) (ht : t ≫ D.b = 𝟙 _) (hπ : ∀ l, t ≫ D.π l = x)
    {i j : ι} (hij : i ≠ j) : Nonempty (D.Crossing t (Equiv.swap i j)) := by
  obtain ⟨a,ha,ha',hc,hs⟩ := one_action p x hx i j hij
  let z := D.product.lift _ a ha'
  have hz : z ≫ D.b = spec (algebraMap k k⟦X⟧) := D.product.lift_over _ _ _
  have he (l : ι) : z ≫ D.π l = a l := D.product.lift_proj _ _ _ l
  have hr : Set.range (η k ≫ z) ⊆ Set.range D.j := by
    apply (D.distinct (SeriesField k) _).mpr
    simpa only [Category.assoc,he] using ha
  refine ⟨⟨z,IsOpenImmersion.lift D.j _ hr,hz,?_,IsOpenImmersion.lift_fac ..,?_⟩⟩
  · apply D.product.ext
    · rw [Category.assoc,hz,ht]
      unfold orig
      rw [spec_comp]
      exact (congrArg spec (RingHom.ext PowerSeries.constantCoeff_C)).trans (Spec.map_id _)
    intro l
    rw [Category.assoc,he,hπ]
    exact hc l
  apply D.product.ext
  · rw [Category.assoc,Category.assoc,D.reindex_over,hz,switch_over]
  intro l
  rw [Category.assoc,Category.assoc,D.reindex_eval,he,he]
  exact hs l

end Ordered
end
end ConjectureE.Symmetric
