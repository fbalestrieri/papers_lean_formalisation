import ConjectureE.SymmetricModels.SheetAction
import ConjectureE.SymmetricModels.DiagonalInertia
import ConjectureE.BrauerGeometry.ProductNormalization

/-! # The restriction to the ordered open has trivial, permutation-invariant sheets -/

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

open EtaleScheme

variable [IsAlgClosed k] [CharZero k] [IsIntegral X] [Nontrivial X] [Smooth p]
    [QuasiCompact p] [Nontrivial ι] [IsIntegral D.P] [Smooth D.b]
    [IsIntegral D.U] [IsSeparated s]
    {o : V ⟶ Y} {f : T ⟶ Y} [IsFinite f] [Etale f]
    (r : Y ⟶ space k) [IsProper r] (ho : o ≫ r = s)
    (C : Sheet (D.q ≫ o) f)

include ho in
theorem sheet (e : k →+* ℂ) (h : FirstVanishes X) {x : space k ⟶ X}
    (hx : x ≫ p = 𝟙 _) :
    IsIso C.g ∧ ∀ i j : ι, i ≠ j →
      ∃ b : C.S ⟶ C.S, b ≫ C.t = C.t ∧ b ≫ C.g = C.g ≫ D.action (Equiv.swap i j) := by
  let t := D.product.lift (𝟙 _) (fun _ => x) (fun _ => hx)
  have ht : t ≫ D.b = 𝟙 _ := D.product.lift_over _ _ _
  have hπ (l : ι) : t ≫ D.π l = x := D.product.lift_proj _ _ _ l
  haveI := LocallyOfFiniteType.isLocallyNoetherian D.b
  have ha : (D.q ≫ o) ≫ r = D.j ≫ D.b := by rw [Category.assoc,ho,D.over]
  obtain ⟨hf,he,hi,sq⟩ := BrauerGeometry.Ordered.extend_cover D.b D.j r (D.q ≫ o)
    ha f C.g C.t C.comm
  let u := C.g ≫ D.j
  let M : Cover D.P := ⟨u.normalization,u.fromNormalization⟩
  haveI : IsIntegral M.X := hi
  haveI : Surjective u.fromNormalization := M.onto
  have move (i j : ι) (hij : i ≠ j) :
      ∃ b : C.S ⟶ C.S, b ≫ C.t = C.t ∧ b ≫ C.g = C.g ≫ D.action (Equiv.swap i j) := by
    obtain ⟨a⟩ := D.crossing hx ht hπ hij
    exact a.permute C sq r ho
  refine ⟨sq.isIso_snd_of_isIso (D.trivial_cover hx ht hπ e h M ?_),move⟩
  intro i j hij
  obtain ⟨a⟩ := D.crossing hx ht hπ hij
  obtain ⟨b,hb,hb'⟩ := move i j hij
  have hr : b ≫ u = u ≫ D.reindex (Equiv.swap i j) := by
    unfold u
    rw [← Category.assoc,hb',Category.assoc,D.action_j,Category.assoc]
  obtain ⟨B,hB,hB'⟩ := normalize_map u b _ hr
  exact ⟨B,hB',a.fixed C sq r ho b hb hb' B hB hB'⟩

end Ordered
end
end ConjectureE.Symmetric
