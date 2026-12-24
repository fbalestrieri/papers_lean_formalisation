import ConjectureE.BrauerGeometry.TraceArithmeticFactor
import ConjectureE.BrauerGeometry.TraceGeometricZero
import ConjectureE.BrauerGeometry.ProductTransfer
import ConjectureE.Adelic.CorrectedTrace

/-! # Generation modulo constants by the incidence trace -/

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

open ProjectiveSpace
open TopologicalSpace
variable {V : Scheme.{0}} {p : X ⟶ space k} {s : V ⟶ space k} {m d n : ℕ}

open RootTrace
namespace Configuration
open Symmetric.Ordered.Change
variable [Nonempty (Fin m)] (D : Symmetric.Ordered p s (Fin m))

variable [NumberField k] [SmoothOfRelativeDimension d p] {q : Y ⟶ space k}
  (hp : Variety p) (hd : 2 ≤ d) (hz : FirstZeros p) (hq : Variety q)
  (o : V ⟶ Y) [IsOpenImmersion o] (ho : o ≫ q = s) (hm : Nontrivial (Fin m))
include hp hd hz hq ho hm

open Adelic Brauer Third

/-- On any smooth projective compactification carrying the finite flat
incidence correspondence, the trace generates the Brauer group modulo
constants. The proof uses the Kummer transfer on the ordered open. -/
theorem generates (E : FlatDiagram q p) (h : D.Transfer E o) : E.Generates := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin m)
  haveI := hp.integral p
  haveI := hq.proper q
  haveI : IsSeparated s := by rw [← ho]; infer_instance
  haveI := nonempty D hp (dimension_two (p := p) hd) hij
  haveI := (ordered_variety D.product hp ((Nat.zero_le _).trans_lt i.isLt)).integral D.b
  haveI := isIntegral_of_isOpenImmersion D.j
  intro t
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk'_surjective (Br₀ q) t
  obtain ⟨n,hn,ht⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (Brauer.torsion b)
  obtain ⟨x,hx⟩ := kummer_lift_of_charZero Y n q hn b ht
  have he : kummerBrauer Y n hn x = b := Subtype.ext hx
  obtain ⟨l,hl,e,w,hw⟩ := arithmetic_factor D hp hd hz hn (rootsPullback o n 2 x)
  obtain ⟨a,ha,ha'⟩ := h l hl w
  have hg : geomRestriction (D.j ≫ D.b) l
      (rootsPullback D.q l 2 (rootsPullback o l 2 (increase e x - a))) = 0 := by
    rw [map_sub,map_sub,increase_pull,map_sub,twice D.q o a,ha',hw,sub_self]
  obtain ⟨c,hc⟩ := constant_of_geometric_zero D hp hd hz hq o ho hm
    (b - E.trace (kummerBrauer X l hl w)) hl _ (by
      rw [← kummerBrauer_natural,map_sub,increase_brauer e hn hl,he,ha]) hg
  have hz : modConstants q (brauerPullback q c) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨c,rfl⟩
  refine ⟨kummerBrauer X l hl w,?_⟩
  have h' := (congrArg (modConstants q) hc).trans hz
  rw [map_sub] at h'
  exact (sub_eq_zero.mp h').symm.trans hb

end Configuration

end
end ConjectureE.BrauerGeometry.Trace
