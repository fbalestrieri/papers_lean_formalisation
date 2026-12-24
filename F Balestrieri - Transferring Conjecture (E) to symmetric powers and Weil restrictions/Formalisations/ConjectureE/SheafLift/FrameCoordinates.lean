import ConjectureE.SheafLift.NormalizeFrames

/-! # Rational coordinates and their restriction to the section -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Pic
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

open UnitChart Divisor ChowFiniteOrder

namespace Frame
variable {z : Rep X} {R : CommRingCat.{0}} {A B C : Frame z}

variable [IsIntegral X]

theorem regular_ratio (ha : At (genericMorphism X) A)
    (hb : At (genericMorphism X) B) {t : X} (hA : t ∈ A.domain) (hB : t ∈ B.domain) :
    ratio ha hb ∈ Regular t := by
  obtain ⟨x,rfl⟩ := cross_range hA hB
  exact (ratio_realizes ha hb).regular x

variable {v : S ⟶ X} {g : Spec X.functionField ⟶ S} {F : Frame (inverse v z)}
    (hg : g ≫ v = genericMorphism X) (hF : At g F) (u : Γ(S,⊤)ˣ)

def coord (hg : g ≫ v = genericMorphism X) (hF : At g F)
    (u : Γ(S,⊤)ˣ) (ha : At (genericMorphism X) A) :=
  ratio (through_change hg ha) hF / unitValue g u

theorem coord_div (ha : At (genericMorphism X) A) (hb : At (genericMorphism X) B) :
    coord hg hF u ha / coord hg hF u hb = ratio ha hb := by
  rw [coord,coord,div_div_div_cancel_right,ratio_div,ratio_change hg ha hb]

variable {P : X → Frame z} (hp : ∀ t, t ∈ (P t).domain)

def equations (hg : g ≫ v = genericMorphism X) (hF : At g F)
    (u : Γ(S,⊤)ˣ) (hp : ∀ t, t ∈ (P t).domain) (x : X) :=
  coord hg hF u (through_of_mem (hp x))

theorem datum : Divisor.Datum (equations hg hF u hp) := by
  intro x t h
  rw [equations,equations,coord_div]
  exact regular_ratio _ _ (h.mem_open (P x).test.hom.isOpenEmbedding.isOpen_range (hp x)) (hp t)

variable [IsIntegral Y] [Flat v] [Mono v]
    {s : Y ⟶ X} {j : Spec Y.functionField ⟶ S}
    {L : Frame (inverse s z)} {n : ℕ}

theorem coord_along (hj : j ≫ v = genericMorphism Y ≫ s)
    (hf : At j F) (hl : At (genericMorphism Y) L) {y : Y} (hL : y ∈ L.domain)
    (ha : At (genericMorphism X) A) (hy : s y ∈ A.domain)
    (e : ratio (through_change hj (marked_of_mem s hy)) hf / unitValue j u =
      ratio (through_change rfl (marked_of_mem s hy)) hl) (n : ℕ) :
    Along s n y (coord hg hF u ha) := by
  obtain ⟨w,hw,ew⟩ := ratio_section hg hj (through_change hg ha) hF
    (through_change hj (marked_of_mem s hy)) hf
  obtain ⟨b,hb,eb⟩ := section_value s v g hg j hj u
  refine ⟨w/b,by rw [map_div,hw,hb]; rfl,?_⟩
  rw [map_div,ew,eb,e]
  exact power_of_regular (regular_ratio _ _ (by rw [domain_change]; exact hy) hL) _

theorem coord_generic {w : Rep S} {b : global (mid (G S))}
    (h : Multiple n (inverse v z) w b) {B : Frame w} (hB : At g B)
    (ha : At (genericMorphism X) A) {x : S} (hx : v x ∈ A.domain) :
    Power n (v x) (coord (F := raised h B) hg hB u ha) := by
  obtain ⟨C,hC⟩ := near w x
  have hc := generic_flat hg hC
  have hr := ratio_regular hg (through_change hg ha)
    (B := raised h C) hc (t := x) (by rw [domain_change]; exact hx) hC
  haveI := stalk_iso v
  have hu := (on_open g v hg u).regular x
  change Power n (v x) (ratio (through_change hg ha) (B := raised h B) hB / unitValue g u)
  rw [← ratio_mul _ (B := raised h C) hc,ratio_raised]
  exact ((power_of_regular hr _).mul (power_pow _ _ _)).div (power_of_regular hu _)

end Frame

end
end ConjectureE.SheafLift.Pic
