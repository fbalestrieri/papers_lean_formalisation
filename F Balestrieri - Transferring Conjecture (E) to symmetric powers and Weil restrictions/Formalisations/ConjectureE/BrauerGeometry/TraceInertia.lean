import ConjectureE.BrauerGeometry.TraceSmooth

/-! # A proper smooth splitting point fixed by inertia -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.BrauerGeometry.Trace

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]

open IsLocalRing
variable [CharZero k] [IsDomain R] [ValuationRing R] [Algebra k R]
    [Algebra R E] [IsFractionRing R E] [Algebra k E] [IsScalarTower k R E]
    {σ : R ≃ₐ[k] R} {τ : Gal(E/k)}
    (hστ : ∀ a, algebraMap R E (σ a) = τ (algebraMap R E a))

local notation "sσ" => spec σ.toAlgHom.toRingHom
local notation "sτ" => spec τ.toAlgHom.toRingHom
local notation "η" => spec (algebraMap R E)

omit [CharZero k] [Algebra k R] [Algebra k E] [IsScalarTower k R E] in
theorem extend_unique (p : X ⟶ Y) [IsSeparated p] (x y : space R ⟶ X)
    (h : x ≫ p = y ≫ p) (e : η ≫ x = η ≫ y) : x = y := by
  let sq : ValuativeCommSq p :=
    ⟨R,E,η ≫ x,x ≫ p,⟨Category.assoc _ _ _⟩⟩
  haveI : Subsingleton sq.commSq.LiftStruct := IsSeparated.valuativeCriterion p sq
  exact congrArg CommSq.LiftStruct.l
    (Subsingleton.elim (⟨x,rfl,rfl⟩ : sq.commSq.LiftStruct) ⟨y,e.symm,h.symm⟩)

include hστ

omit [CharZero k] [IsScalarTower k R E] in
theorem extend_fixed (p : Y ⟶ space k) [IsSeparated p] (x : space R ⟶ Y)
    (hx : x ≫ p = spec (algebraMap k R)) (e : sτ ≫ η ≫ x = η ≫ x) : sσ ≫ x = x := by
  apply extend_unique (E := E) p
  · rw [Category.assoc,hx,spec_comp,show σ.toAlgHom.toRingHom.comp (algebraMap k R) =
      algebraMap k R from RingHom.ext (fun a => σ.commutes a)]
  · have he : η ≫ sσ = sτ ≫ η := by
      rw [spec_comp,spec_comp];exact congrArg spec (RingHom.ext hστ)
    rw [← Category.assoc,he,Category.assoc,e]

/-- On a trait the lift to the smooth splitting space can be chosen to
respect the inertia involution, even when the initial lift does not. -/
theorem invariant_lift [HenselianLocalRing R] (hσ : ∀ a, residue R (σ a) = residue R a)
    (hs : ∀ a, σ (σ a) = a) {p : Y ⟶ space k} (hp : Variety p)
    {b : Brauer.Br Y} (M : SplittingModel p b)
    (u : space E ⟶ Y) (hu : u ≫ p = spec (algebraMap k E))
    (hf : sτ ≫ u = u) (hb : brauerPullback u b = 0) :
    ∃ v : space E ⟶ M.total, v ≫ M.map = u ∧ sτ ≫ v = v := by
  haveI := hp.proper p
  haveI := M.projective.proper _
  obtain ⟨v,hv⟩ := M.lift u hb
  let q := M.map ≫ p
  let sq : ValuativeCommSq q := ⟨R,E,v,spec (algebraMap k R),⟨by
    change v ≫ M.map ≫ p = η ≫ spec (algebraMap k R)
    rw [← Category.assoc,hv,hu,spec_comp,← IsScalarTower.algebraMap_eq k R E]⟩⟩
  have hc : (@UniversallyClosed : MorphismProperty Scheme) q := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  letI : sq.commSq.HasLift := hc.1 sq
  let z := sq.commSq.lift
  have hz : η ≫ z = v := sq.commSq.fac_left
  let y := z ≫ M.map
  have ey : y ≫ p = spec (algebraMap k R) := (Category.assoc ..).trans sq.commSq.fac_right
  have hy : η ≫ y = u := by rw [show y = _ from rfl,← Category.assoc,hz,hv]
  obtain ⟨a,ha,ea⟩ := smooth_fixed hσ hs M.map y (extend_fixed hστ p y ey (by rw [hy,hf]))
    (spec (residue R) ≫ z) (Category.assoc ..)
  refine ⟨η ≫ a,by rw [Category.assoc,ha,hy],?_⟩
  have he : η ≫ sσ = sτ ≫ η := by
    rw [spec_comp,spec_comp];exact congrArg spec (RingHom.ext hστ)
  rw [← Category.assoc,← he,Category.assoc,ea]

end
end ConjectureE.BrauerGeometry.Trace
