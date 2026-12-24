import ConjectureE.Gabber.CompatibleElements
import ConjectureE.Gabber.FaithfulReflection

/-! # A single module presenting all the local data -/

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

/-- The descended module together with its comparison maps. -/
structure Solution where
  obj : ModObj R
  inc : ∀ {A : Type} [CommRing A] [Algebra R A] (a : D.Mark A), obj → F.obj a
  cart : ∀ {A : Type} [CommRing A] [Algebra R A] (a : D.Mark A),
    Cartesian (algebraMap R A) (inc a)
  natural : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (a : D.Mark A) (b : D.Mark B) (f : A →ₐ[R] B) (x : obj),
    F.map a b f (inc a x) = inc b x

variable {F} {s : D.Mark S} {a : D.Mark A} [Module.FaithfullyFlat R S] [Algebra.Etale R S]

theorem cart_of_matches {L : Type} [AddCommGroup L] [Module R L]
    {u : L → F.obj s} (hu : Cartesian (algebraMap R S) u)
    {v : L → F.obj a} (h : ∀ m, F.Matches (u m) (v m)) :
    Cartesian (algebraMap R A) v := by
  obtain ⟨t⟩ := D.refine (B := A ⊗[R] S) a
  have ht := F.cart a t includeLeft
  have hff : (includeLeft : A →ₐ[R] A ⊗[R] S).toRingHom.FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat A (A ⊗[R] S))
  have he : F.map a t includeLeft ∘ v = F.map s t includeRight ∘ u :=
    funext fun m => (h m t includeRight includeLeft).symm
  have hc : Cartesian ((includeLeft : A →ₐ[R] A ⊗[R] S).toRingHom.comp (algebraMap R A))
      (F.map a t includeLeft ∘ v) := by
    have e : (includeLeft : A →ₐ[R] A ⊗[R] S).toRingHom.comp (algebraMap R A) =
        (includeRight : S →ₐ[R] A ⊗[R] S).toRingHom.comp (algebraMap R S) :=
      (includeLeft : A →ₐ[R] A ⊗[R] S).comp_algebraMap.trans
        (includeRight : S →ₐ[R] A ⊗[R] S).comp_algebraMap.symm
    rw [he,e]
    exact (F.cart s t includeRight).comp hu
  refine ht.reflect hff ⟨?_,?_⟩ hc
  · intro x y
    apply ht.injective hff
    rw [ht.lin.add]
    exact hc.lin.add x y
  · intro r x
    apply ht.injective hff
    rw [ht.lin.smul]
    exact hc.lin.smul r x

theorem solve (F : Family D) (s : D.Mark S) : Nonempty F.Solution := by
  obtain ⟨p⟩ := D.refine (B := Pair R S) s
  haveI : Algebra.Etale R (Pair R S) := Algebra.Etale.comp R S _
  obtain ⟨q⟩ := D.refine (B := Triple R S) s
  obtain ⟨L,_,_,u,hu,hu'⟩ := (F.datum s p q).effective
  have hm (x : L) : F.Matches (u x) (u x) :=
    matches_tensor p ((hu' _).mp ⟨x,rfl⟩)
  have ex {A : Type} [CommRing A] [Algebra R A] (a : D.Mark A) (x : L) :
      ∃ y : F.obj a, F.Matches (u x) y := (Matches.extend (hm x) a).exists
  let v : ∀ {A : Type} [CommRing A] [Algebra R A] (a : D.Mark A), L → F.obj a :=
    fun a x => (ex a x).choose
  have hv {A : Type} [CommRing A] [Algebra R A] (a : D.Mark A) (x : L) :
      F.Matches (u x) (v a x) := (ex a x).choose_spec
  refine ⟨mods R L,v,fun a => cart_of_matches hu (hv a),?_⟩
  intro A B _ _ _ _ a b f x
  exact Matches.unique (Matches.map (hv a x) b f) (hv b x)

end Family
end Cech

end
end ConjectureE.Gabber
