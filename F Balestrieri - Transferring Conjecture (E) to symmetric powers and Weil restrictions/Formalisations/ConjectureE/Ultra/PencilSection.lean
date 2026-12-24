import ConjectureE.Ultra.PencilEmbeddings
import ConjectureE.Ultra.PencilClearing
import ConjectureE.Ultra.UniversalDomains

/-! # Geometric integrality of a generic linear section -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Pencil
variable {F L : Type} [Field F] [Field L] [Algebra F L]

variable {x y : L} {h : Function.Injective (atPair F x y)} [Algebra (Params F) (Line L)]
    (e : algebraMap (Params F) (Line L) = inclusion h)

include e in
theorem join_constants :
    ∃ f : L ⊗[F] L →+* Line L ⊗[Params F] Line L,
      (∀ a, f (l F L a) = l (Params F) (Line L) (coeff L a)) ∧
      (∀ a, f (r F L a) = r (Params F) (Line L) (coeff L a)) := by
  let i := (l (Params F) (Line L)).toRingHom.comp (coeff L)
  let j := (r (Params F) (Line L)).toRingHom.comp (coeff L)
  have hc : i.comp (algebraMap F L) = j.comp (algebraMap F L) := by
    apply RingHom.ext
    intro a
    have H := agree e (algebraMap F (Params F) a)
    rw [inclusion_const,IsScalarTower.algebraMap_apply F L (Line L)] at H
    exact H
  exact join i j hc

include e in
theorem integral_square [Infinite L] [IsDomain (L ⊗[F] L)] :
    IsDomain (Line L ⊗[Params F] Line L) := by
  let E := FractionRing (L ⊗[F] L)
  let f := algebraMap (L ⊗[F] L) E
  have hf : Function.Injective f := IsFractionRing.injective _ _
  obtain ⟨i,j,hi,hj,he⟩ := embeddings h f hf
  rw [← e] at he
  obtain ⟨π,hπi,hπj⟩ := join i j he
  obtain ⟨g,hl,hr⟩ := join_constants e
  have hπ : π.comp g = f := by
    apply join_ext
    · intro a
      rw [RingHom.comp_apply,hl,hπi,hi]
    intro a
    rw [RingHom.comp_apply,hr,hπj,hj]
  have hD (a) (ha : a ∈ g.range) (he : π a = 0) : a = 0 := by
    obtain ⟨t,rfl⟩ := ha
    have ht : t = 0 := hf (by rw [← hπ,RingHom.comp_apply,he,map_zero])
    rw [ht,map_zero]
  apply Function.Injective.isDomain π
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  exact (clear_square e g.range (fun a => ⟨_,hl a⟩) (fun a => ⟨_,hr a⟩) z).eq_zero π hD hz

include e in
/-- If the ground field has characteristic zero and x and y are algebraically
independent coordinates on a geometrically integral variety, the function
field of the generic section x + ty = c is geometrically integral over the
two-parameter field. -/
theorem geometric_section [CharZero F] (u : UniversalDomain F L) :
    UniversalDomain (Params F) (Line L) := by
  haveI := u L
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  haveI := integral_square e
  exact universal_of_square _ _

end Pencil
end
end ConjectureE.Ultra
