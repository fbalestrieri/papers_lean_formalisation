import ConjectureE.BrauerGeometry.TraceDouble
import ConjectureE.BrauerGeometry.TraceFixedField
import ConjectureE.BrauerGeometry.SplittingSpaces

/-! # Descent of the specialized Brauer class to the common fixed field -/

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

namespace TwoStep

open IsLocalRing
variable (D : TwoStep k)

local notation "sτ" => spec D.outer.τ.toAlgHom.toRingHom
local notation "sυ" => spec D.υ.toAlgHom.toRingHom

variable [CharZero k]

/-- The extension is taken inside the given arc, so the two automorphisms
of the ordered point act over the same base. -/
theorem split_descent {p : Y ⟶ space k} (hp : Variety p)
    (b : Brauer.Br Y) (o : X ⟶ Y)
    (x : space D.outer.E ⟶ X) (hx : x ≫ o ≫ p = spec (algebraMap k D.outer.E))
    (hf : sτ ≫ x = x) (hf' : sυ ≫ x = x)
    (hb : brauerPullback (x ≫ o) b = 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra F D.outer.E) (_ : Algebra.Etale F D.outer.E)
      (σ ρ : D.outer.E →ₐ[F] D.outer.E), (∀ a, σ a = D.outer.τ a) ∧ (∀ a, ρ a = D.υ a) ∧
        ∃ y : space F ⟶ X, spec (algebraMap F D.outer.E) ≫ y = x ∧
          brauerPullback (y ≫ o) b = 0 := by
  obtain ⟨M⟩ := (Gabber.Twist.Veronese.splitting_spaces k).models _ p hp b
  obtain ⟨v,hv,ht,hu⟩ := D.lift_pair hp M (x ≫ o) ((Category.assoc ..).trans hx)
    (by rw [← Category.assoc,hf]) (by rw [← Category.assoc,hf']) hb
  let w := pullback.lift x v hv.symm
  have H (f : space D.outer.E ⟶ space D.outer.E) (fx : f ≫ x = x) (fv : f ≫ v = v) :
      f ≫ w = w := by
    apply pullback.hom_ext <;> simp only [w,Category.assoc,pullback.lift_fst,pullback.lift_snd,fx,fv]
  obtain ⟨F,_,_,_,σ,ρ,hσ,hρ,y,hy⟩ := fixed_descent D.outer_involution D.inner_involution
    D.commute w (H _ hf ht) (H _ hf' hu)
  refine ⟨F,inferInstance,inferInstance,inferInstance,σ,ρ,hσ,hρ,y ≫ pullback.fst o M.map,?_,?_⟩
  · rw [← Category.assoc,hy,pullback.lift_fst]
  rw [Category.assoc,pullback.condition,brauerPullback_comp,AddMonoidHom.comp_apply,
    brauerPullback_comp,AddMonoidHom.comp_apply,M.killed,map_zero,map_zero]

end TwoStep

end
end ConjectureE.BrauerGeometry.Trace
