import ConjectureE.BrauerGeometry.TraceSymmetry

/-! # Arithmetic descent of classes with geometrically trivial ordered restriction -/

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

theorem constant_of_geometric_zero (u : Brauer.Br Y)
    (hn : 0 < n) (x : H V n 2)
    (hb : kummerBrauer V n hn x = brauerPullback o u)
    (hx : geomRestriction (D.j ≫ D.b) n (rootsPullback D.q n 2 x) = 0) :
    ∃ a : Brauer.Br (space k), u = brauerPullback q a := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne (Fin m)
  haveI := hp.smooth
  haveI := hp.integral p
  haveI := hp.geometricallyIntegral
  haveI := hq.integral q
  haveI := hq.smooth
  haveI := hq.proper q
  haveI : IsSeparated s := by rw [← ho]; infer_instance
  have dim := dimension_two (p := p) hd
  haveI := nontrivial_two dim
  haveI := nonempty D hp dim hij
  haveI : Nonempty V := ⟨D.q (Classical.arbitrary D.U)⟩
  obtain ⟨hs,hg,he,hc⟩ := open_variety D hp ((Nat.zero_le _).trans_lt i.isLt)
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton (D.j ≫ D.b)
  have hz' := (first_second D hp hd hz).1
  obtain ⟨a,ha⟩ := arithmetic_kernel _ hn hz' (AddMonoidHom.mem_ker.mpr hx)
  let c := kummerBrauer (space k) n hn a
  refine ⟨c,sub_eq_zero.mp (open_brauer_injective q o ?_)⟩
  rw [map_zero]
  apply normalized D hij hq o ho (u - brauerPullback q c) hn
    (x - rootsPullback s n 2 a)
  · rw [map_sub,hb,← kummerBrauer_natural,map_sub,← ho,brauerPullback_comp]
    rfl
  · rw [map_sub,twice,D.over,ha,sub_self]
  · exact arithmetic_picard _ hn hz'
  · rw [D.over]
    exact ground_constant _ hz'

end Configuration

end
end ConjectureE.BrauerGeometry.Trace
