import ConjectureE.SymmetricModels.OrderRestrictions
import ConjectureE.BrauerGeometry.FibreCommon

/-! # Triviality of finite étale covers of a proper smooth model of the unordered configuration -/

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

variable {o : V ⟶ Y} {f : T ⟶ Y} (C : Sheet (D.q ≫ o) f)

theorem all_moves
    (move : ∀ i j : ι, i ≠ j →
      ∃ b : C.S ⟶ C.S, b ≫ C.t = C.t ∧ b ≫ C.g = C.g ≫ D.action (Equiv.swap i j))
    (σ : Equiv.Perm ι) :
    ∃ b : C.S ⟶ C.S, b ≫ C.t = C.t ∧ b ≫ C.g = C.g ≫ D.action σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨𝟙 _,Category.id_comp _,by rw [D.action_one,Category.comp_id,Category.id_comp]⟩
  | swap_mul σ i j hij ih =>
    obtain ⟨b,hb,hb'⟩ := move i j hij
    obtain ⟨c,hc,hc'⟩ := ih
    refine ⟨b ≫ c,by rw [Category.assoc,hc,hb],?_⟩
    rw [Category.assoc,hc',← Category.assoc,hb',Category.assoc,D.action_mul]

theorem descend [IsAlgClosed k] [IsOpenImmersion o] [IsFinite f] [Etale f]
    [IrreducibleSpace T] [PreconnectedSpace Y] (r : Y ⟶ space k) [LocallyOfFiniteType r]
    (h : IsIso C.g ∧ ∀ i j : ι, i ≠ j →
      ∃ b : C.S ⟶ C.S, b ≫ C.t = C.t ∧ b ≫ C.g = C.g ≫ D.action (Equiv.swap i j)) :
    IsIso f := by
  obtain ⟨hg,move⟩ := h
  apply CoverDescent.iso_of_unique r f (Set.range C.t) C.t.isOpenMap.isOpen_range
    (Set.range_nonempty C.t)
  intro x y _ e hx hy
  obtain ⟨u,rfl⟩ := Gabber.Twist.Weight.Fibre.lift_geometric C.t x
    (hx (Set.mem_range_self _))
  obtain ⟨v,rfl⟩ := Gabber.Twist.Weight.Fibre.lift_geometric C.t y
    (hy (Set.mem_range_self _))
  have he : (u ≫ C.g) ≫ D.q = (v ≫ C.g) ≫ D.q := by
    apply (cancel_mono o).mp
    simp only [Category.assoc,C.comm] at e ⊢
    exact e
  obtain ⟨σ,hσ⟩ := D.transitive _ _ he
  obtain ⟨b,hb,hb'⟩ := D.all_moves C move σ
  have E : u ≫ b = v := by
    apply (cancel_mono C.g).mp
    rw [Category.assoc,hb',← Category.assoc,hσ]
  rw [← E,Category.assoc,hb]

theorem nontrivial [IsAlgClosed k] [IsReduced X] [Nontrivial ι] [Nonempty D.U]
    [LocallyOfFiniteType D.b] : Nontrivial X := by
  obtain ⟨z,hz⟩ := SpreadCover.field_point (D.j ≫ D.b) (𝟙 _)
  let a (i : ι) := z ≫ D.j ≫ D.π i
  have he (i : ι) : a i ≫ p = 𝟙 _ := by
    unfold a
    rw [Category.assoc,Category.assoc,D.product.over,hz]
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  rcases subsingleton_or_nontrivial X with h|h
  · haveI := isClosedImmersion_of_comp_eq_id p (a i) (he i)
    haveI : Surjective (a i) := ⟨fun x => ⟨IsLocalRing.closedPoint k,h.elim _ _⟩⟩
    haveI := isIso_of_isClosedImmersion_of_surjective (a i)
    haveI : IsIso (a i ≫ p) := by rw [he]; infer_instance
    haveI := IsIso.of_isIso_comp_left (a i) p
    have eq : a i = a j := (cancel_mono p).mp ((he i).trans (he j).symm)
    exact (hij (D.injective z eq)).elim
  exact h

theorem trivial_model [IsAlgClosed k] [CharZero k] [IsIntegral X] [Smooth p]
    [QuasiCompact p] [Nontrivial ι] [IsIntegral D.P] [Smooth D.b]
    [QuasiCompact D.b] [IsIntegral D.U] [IsSeparated s]
    [IsOpenImmersion o] [IsIntegral Y]
    (r : Y ⟶ space k) [IsProper r] [Smooth r] (ho : o ≫ r = s)
    (e : k →+* ℂ) (h : FirstVanishes X) : TrivialCovers Y := by
  haveI := D.nontrivial
  haveI := LocallyOfFiniteType.isLocallyNoetherian D.b
  obtain ⟨x,hx⟩ := SpreadCover.field_point p (𝟙 _)
  intro T f hc hf he
  haveI := CurveMap.smooth_integral_of_connected (f ≫ r)
  haveI : Surjective f := (show EtaleScheme.Cover Y from ⟨T,f⟩).onto
  obtain ⟨C⟩ := Sheet.exists_sheet (D.j ≫ D.b) (D.q ≫ o) f
  exact D.descend C r (D.sheet r ho C e h hx)

end Ordered
end
end ConjectureE.Symmetric
