import ConjectureE.DivisionTheory.DivisionEtaleLocal

/-! # The intersection of the height-one localizations of a normal domain -/

namespace ConjectureE.DivisionTheory.Division
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open scoped nonZeroDivisors TensorProduct KaehlerDifferential
open IsLocalRing
variable {k K L : Type} [Field k] [Field K] [Field L]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

variable [Algebra S K]

/-- Denominators of an element of an extension field. -/
def denominator (S : Type) [CommRing S] [Algebra S K] (x : K) : Ideal S where
  carrier := {a | IsLocalization.IsInteger S (x * algebraMap S K a)}
  zero_mem' := by exact ⟨0,by rw [map_zero,mul_zero]⟩
  add_mem' := by
    rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u + v,by rw [map_add,hu,hv,map_add,mul_add]⟩
  smul_mem' := by
    rintro a b ⟨u,hu⟩
    exact ⟨u*a,by rw [smul_eq_mul,map_mul,hu,map_mul]; ring⟩

theorem denominator_mul (x : K) (a b : S) :
    b ∈ denominator S (x * algebraMap S K a) ↔ a*b ∈ denominator S x := by
  change IsLocalization.IsInteger S (_ * algebraMap S K b) ↔
    IsLocalization.IsInteger S (_ * algebraMap S K (a*b))
  rw [map_mul,mul_assoc]

theorem denominator_ne_top {x : K} (h : ¬ IsLocalization.IsInteger S x) :
    denominator S x ≠ ⊤ := by
  intro e
  have ha : IsLocalization.IsInteger S (x * algebraMap S K 1) := (Ideal.eq_top_iff_one _).mp e
  rw [map_one,mul_one] at ha
  exact h ha

theorem denominator_mono (x : K) (a : S) :
    denominator S x ≤ denominator S (x * algebraMap S K a) :=
  fun _ h => (denominator_mul ..).mpr ((denominator S x).mul_mem_left a h)

theorem maximal_denominator [IsNoetherianRing S] {x : K}
    (h : ¬ IsLocalization.IsInteger S x) :
    ∃ y : K, denominator S x ≤ denominator S y ∧
      ¬ IsLocalization.IsInteger S y ∧ (denominator S y).IsPrime := by
  let C := {I : Ideal S | ∃ y : K, denominator S x ≤ I ∧
    ¬ IsLocalization.IsInteger S y ∧ I = denominator S y}
  obtain ⟨_,⟨y,hle,hy,rfl⟩,hm⟩ := (IsNoetherian.wf (R := S) (M := S)
    inferInstance).has_min C ⟨_,x,le_rfl,h,rfl⟩
  refine ⟨y,hle,hy,denominator_ne_top hy,?_⟩
  intro a b hab
  by_cases ha : a ∈ denominator S y
  · exact Or.inl ha
  right
  by_contra hb
  exact hm _ ⟨_,hle.trans (denominator_mono y a),ha,rfl⟩ (lt_of_le_not_ge (denominator_mono y a)
    (fun h => hb (h ((denominator_mul y a b).mpr hab))))

variable [IsDomain S] [IsNoetherianRing S] [IsIntegrallyClosed S] [IsFractionRing S K]

theorem denominator_height {x : K} (h : ¬ IsLocalization.IsInteger S x)
    (hp : (denominator S x).IsPrime) : (denominator S x).height = 1 := by
  let I := denominator S x
  haveI : I.IsPrime := hp
  obtain ⟨s,hs⟩ := IsLocalization.exists_integer_multiple' S⁰ x
  have hn : s.val ≠ 0 := nonZeroDivisors.ne_zero s.property
  have hh : I ≠ ⊥ := fun h => hn (show s.val ∈ (⊥ : Ideal S) from h ▸ (show s.val ∈ I from hs))
  have hl := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hh)
  rw [Ideal.height_bot,zero_add] at hl
  refine le_antisymm ?_ hl
  let M := Submodule.map (Algebra.linearMap S K) I
  have he : ¬ ∀ z ∈ M, x * z ∈ M := by
    intro g
    have H := isIntegral_of_smul_mem_submodule M ?_ ?_ x g
    · exact h (IsIntegrallyClosed.algebraMap_eq_of_integral H)
    · rw [Submodule.ne_bot_iff]
      exact ⟨_,⟨s.val,hs,rfl⟩,IsFractionRing.to_map_eq_zero_iff.not.mpr hn⟩
    exact Submodule.FG.map _ (IsNoetherian.noetherian _)
  push Not at he
  obtain ⟨_,⟨a,ha,rfl⟩,hg⟩ := he
  obtain ⟨b,hb⟩ := (show IsLocalization.IsInteger S (x * algebraMap S K a) from ha)
  have hc : b ∉ I := fun h => hg ⟨b,h,hb⟩
  apply Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {a}) I
  refine ⟨⟨hp,I.span_singleton_le_iff_mem.mpr ha⟩,?_⟩
  rintro J ⟨hj,hj'⟩ hji z hz
  obtain ⟨w,hw⟩ := (show IsLocalization.IsInteger S (x * algebraMap S K z) from hz)
  have H : b*z = w*a := by
    apply IsFractionRing.injective S K
    rw [map_mul,map_mul,hb,hw]
    ring
  exact (hj.mem_or_mem (show b*z ∈ J from H.symm ▸ J.mul_mem_left w
    (hj' (Ideal.mem_span_singleton_self a)))).resolve_left (fun h => hc (hji h))

theorem integral_of_height_one {x : K}
    (h : ∀ q : Ideal S, q.IsPrime → q.height = 1 → ∃ s ∉ q, s ∈ denominator S x) :
    IsLocalization.IsInteger S x := by
  by_contra hn
  obtain ⟨y,hxy,hy,hp⟩ := maximal_denominator hn
  obtain ⟨_,hs,hs'⟩ := h _ hp (denominator_height hy hp)
  exact hs (hxy hs')

end
end ConjectureE.DivisionTheory.Division
