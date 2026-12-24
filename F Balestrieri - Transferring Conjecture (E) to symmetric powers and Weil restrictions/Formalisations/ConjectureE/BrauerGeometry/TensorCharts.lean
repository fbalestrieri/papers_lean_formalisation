import ConjectureE.BrauerGeometry.TensorPoints
import ConjectureE.BrauerGeometry.TensorTransport
import ConjectureE.BrauerGeometry.ImageDescent
import ConjectureE.BrauerGeometry.VeroneseEmbedding

/-! # Projective charts of the splitting scheme -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

open scoped TensorProduct
open Twisted
variable {F H J : Twisted z ⊤ r} {m : ℕ}

open OpenPair
namespace Veronese

variable {E : Twisted z ⊤ 1} {a b : Point z ⊤}

open Param BrauerGeometry.Image AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K k : Type} [Field K] [Field k]
variable {D : Coordinates E}
namespace Frame

variable (C B : Frame D m) {σ : C.pt.R →+* K} {τ : B.pt.R →+* K}

/-- Two frames give the same geometric locus in the ambient projective space. -/
theorem match_form [IsAlgClosed K] (h : spec σ ≫ C.pt.P.map = spec τ ≫ B.pt.P.map)
    (v : E.obj C.pt →ₛₗ[σ] K) (hv : v ≠ 0) :
    ∃ (w : E.obj B.pt →ₛₗ[τ] K), w ≠ 0 ∧ ∃ c : Kˣ,
      ∀ i, values D (B.l 0) w i = c.val * values D (C.l 0) v i := by
  obtain ⟨a,f,g,ρ,hf,hg⟩ := common_point σ τ h
  obtain ⟨z,hz⟩ := extendForm f hf v
  have hn : z ≠ 0 := by
    intro e
    apply hv
    ext x
    rw [← hz x,e]; rfl
  let w := restrictForm g hg z
  let l := alongBasis f C.l
  obtain ⟨r,hr⟩ := values_along (D := D) f hf C.l l
  obtain ⟨s,hs⟩ := values_along (D := D) g hg B.l l
  refine ⟨w,restrictForm_ne_zero g hg hn,s⁻¹ * r,fun i => ?_⟩
  rw [Units.val_mul,mul_assoc,← hr v z hz,hs w z (fun _ => rfl),Units.inv_mul_cancel_left]

variable (p : X ⟶ space k) (hn : 0 < n)

def fieldMap : k →+* C.pt.R := (Spec.preimage (C.pt.P.map ≫ p)).hom

theorem fieldMap_eq : spec (C.fieldMap p) = C.pt.P.map ≫ p := Spec.map_preimage _

def chart : BrauerGeometry.Image.Chart p m D.d where
  U := space C.pt.R
  i := C.pt.P.map
  q := spec (C.fieldMap p)
  «over» := (C.fieldMap_eq p).symm
  embedding := (C.full.family C.e hn).embedding (C.fieldMap p)
  embedding_first := (C.full.family C.e hn).embedding_fst _

theorem cover (h : E.Bundle (m+1)) :
    Chart.Cover (fun C : Frame D m => C.chart p hn) := frame_cover D h

theorem display (x : space K ⟶ overP (spec (C.fieldMap p)) m)
    (hx : x ≫ first (spec (C.fieldMap p)) m = spec σ)
    (v : E.obj C.pt →ₛₗ[σ] K)
    (hv : Shows (σ.comp (C.fieldMap p)) (fun i => v (C.e i))
      (x ≫ second (spec (C.fieldMap p)) m)) :
    Shows (σ.comp (C.fieldMap p)) (values D (C.l 0) v)
      (x ≫ (C.chart p hn).embedding ≫ second (spec (C.fieldMap p)) D.d) := by
  have he := (C.full.family C.e hn).embedding_shows (C.fieldMap p) x hx hv
  have ht : Param.Veronese.values (forms D (C.l 0) C.e) σ (fun i => v (C.e i)) =
      values D (C.l 0) v := funext (eval_forms D (C.l 0) C.e v)
  rw [ht] at he
  exact he

theorem form_of_point (x : space K ⟶ overP (spec (C.fieldMap p)) m)
    (hx : x ≫ first (spec (C.fieldMap p)) m = spec σ) :
    ∃ (v : E.obj C.pt →ₛₗ[σ] K), v ≠ 0 ∧ Shows (σ.comp (C.fieldMap p)) (values D (C.l 0) v)
      (x ≫ (C.chart p hn).embedding ≫ second (spec (C.fieldMap p)) D.d) := by
  obtain ⟨w,hw⟩ := Param.Veronese.Family.normal (C.fieldMap p) x hx
  refine ⟨evalBasis C.e σ w,?_,C.display p hn x hx _ ?_⟩
  · intro h
    obtain ⟨j,hj,_⟩ := hw
    have e := evalBasis_eq C.e σ w j
    rw [h,hj] at e
    exact zero_ne_one e
  · simpa only [evalBasis_eq] using hw.shows

theorem point_of_form (v : E.obj C.pt →ₛₗ[σ] K) (hv : v ≠ 0) :
    ∃ (x : space K ⟶ overP (spec (C.fieldMap p)) m), x ≫ first (spec (C.fieldMap p)) m = spec σ ∧
      Shows (σ.comp (C.fieldMap p)) (values D (C.l 0) v)
        (x ≫ (C.chart p hn).embedding ≫ second (spec (C.fieldMap p)) D.d) := by
  obtain ⟨i,hi⟩ : ∃ i, v (C.e i) ≠ 0 := by
    by_contra! h
    exact hv (C.e.ext h)
  obtain ⟨y,hy⟩ := shows_exists (v := fun i => v (C.e i)) (σ.comp (C.fieldMap p)) i
    (isUnit_iff_ne_zero.mpr hi)
  have he : spec σ ≫ spec (C.fieldMap p) = y ≫ projectiveStructure k m := by
    rw [hy.over,spec_comp]
  let x := pullback.lift (spec σ) y he
  refine ⟨x,pullback.lift_fst ..,C.display p hn x (pullback.lift_fst ..) v ?_⟩
  rwa [show x ≫ second _ _ = y from pullback.lift_snd ..]

theorem agrees : (C.chart p hn).Agrees (B.chart p hn) := by
  intro K _ _ x u h
  let σ := (Spec.preimage (x ≫ first (spec (C.fieldMap p)) m)).hom
  let τ := (Spec.preimage (show space K ⟶ space B.pt.R from u)).hom
  have he : x ≫ first (spec (C.fieldMap p)) m = spec σ := (Spec.map_preimage _).symm
  have hu : spec τ = u := Spec.map_preimage _
  have g : spec σ ≫ C.pt.P.map = spec τ ≫ B.pt.P.map := by
    rw [← he,hu,Category.assoc]; exact h
  obtain ⟨v,hv,hx⟩ := C.form_of_point p hn x he
  obtain ⟨w,hw,c,hwv⟩ := C.match_form B g v hv
  obtain ⟨y,hy,hz⟩ := B.point_of_form p hn w hw
  have e : σ.comp (C.fieldMap p) = τ.comp (B.fieldMap p) := by
    apply spec_inj
    rw [← spec_comp,← spec_comp,C.fieldMap_eq,B.fieldMap_eq,← Category.assoc,g,Category.assoc]
  rw [e] at hx
  exact ⟨y,hy.trans hu,hz.unique (hx.scaled c hwv)⟩

theorem descend (hp : Variety p) (h : E.Bundle (m+1)) :
    ∃ (Y : Scheme.{0}) (j : Y ⟶ overP p D.d), IsClosedImmersion j ∧
      Smooth (j ≫ first p D.d) ∧ ProjectiveOver ((j ≫ first p D.d) ≫ p) ∧
      ∀ C : Frame D m, (C.chart p hn).Realizes j :=
  Chart.descend (fun C : Frame D m => C.chart p hn) hp (cover p hn h)
    (fun C B => C.agrees B p hn)

end Frame
end Veronese
end Twist
end
end ConjectureE.Gabber
