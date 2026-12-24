import ConjectureE.Gabber.MarkedModules

/-! # Compatibility of local elements on all common refinements -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open scoped TensorProduct
open Algebra.TensorProduct
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

namespace Cech
variable {D : Atlas R} [Algebra R S] [Algebra R A] [Algebra R B] [Algebra R C]

namespace Family
variable (F : Family D)

def Matches {s : D.Mark S} {a : D.Mark A} (x : F.obj s) (y : F.obj a) : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra R B] (b : D.Mark B) (f : S →ₐ[R] B)
    (g : A →ₐ[R] B), F.map s b f x = F.map a b g y

variable {F} {s : D.Mark S} {a : D.Mark A} {b : D.Mark B} {x : F.obj s} {y : F.obj a}

theorem matches_tensor (t : D.Mark (S ⊗[R] A))
    (h : F.map s t includeLeft x = F.map a t includeRight y) : F.Matches x y := by
  intro B _ _ b f g
  let v := Algebra.TensorProduct.lift f g (fun i j => Commute.all (f i) (g j))
  have hl : v.comp includeLeft = f := lift_comp_includeLeft f g (fun i j => Commute.all (f i) (g j))
  have hr : v.comp includeRight = g := lift_comp_includeRight f g (fun i j => Commute.all (f i) (g j))
  rw [← hl,← hr,← F.comp s t,← F.comp a t,h]

theorem Matches.symm (h : F.Matches x y) : F.Matches y x :=
  fun _ f g => (h _ g f).symm

theorem Matches.map (h : F.Matches x y) (b : D.Mark B) (f : A →ₐ[R] B) :
    F.Matches x (F.map a b f y) := by
  intro C _ _ c i j
  rw [F.comp]
  exact h _ _ _

theorem Matches.unique [Module.FaithfullyFlat R S] [Algebra.Etale R S]
    {y' : F.obj a} (h : F.Matches x y) (h' : F.Matches x y') : y = y' := by
  obtain ⟨t⟩ := D.refine (B := A ⊗[R] S) a
  apply (F.cart a t includeLeft).injective
  · exact RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance :
      Module.FaithfullyFlat A (A ⊗[R] S))
  · exact (h t includeRight includeLeft).symm.trans (h' t includeRight includeLeft)

theorem glue [Algebra A B] [IsScalarTower R A B] [Module.FaithfullyFlat A B]
    [Algebra.Etale A B] (a : D.Mark A) (b : D.Mark B) (f : S →ₐ[R] B)
    (hx : F.Matches x x) :
    ∃! y : F.obj a, F.map a b (IsScalarTower.toAlgHom R A B) y = F.map s b f x := by
  obtain ⟨p⟩ := D.refine (B := Pair A B) b
  let j := IsScalarTower.toAlgHom R A B
  let u := (first A B).restrictScalars R
  let v := (second A B).restrictScalars R
  refine equalizer (R := A) (S := B) (P := F.obj p) (F.cart a b j)
    (F.cart b p u).lin (F.cart b p v) (fun m => ?_) _ ?_
  · have h : u.comp j = v.comp j := by
      ext t
      exact ((first A B).commutes t).trans ((second A B).commutes t).symm
    rw [F.comp,F.comp,h]
  · rw [F.comp,F.comp]
    exact hx _ _ _

theorem Matches.extend [Module.FaithfullyFlat R S] [Algebra.Etale R S]
    (hx : F.Matches x x) (a : D.Mark A) : ∃! y : F.obj a, F.Matches x y := by
  obtain ⟨t⟩ := D.refine (B := A ⊗[R] S) a
  obtain ⟨y,hy,_⟩ := glue a t includeRight hx
  have h : F.Matches x y := Matches.symm (matches_tensor t hy)
  exact ⟨y,h,fun _ e => e.unique h⟩

end Family
end Cech

end
end ConjectureE.Gabber
