import ConjectureE.Ultra.UltraAffine

/-! # Iterated ultraproducts and descent of an affine point avoiding a function -/

open Filter
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {ι J : Type} (V : Ultrafilter J) (U : Ultrafilter ι) (F : ι → Type)
    [∀ i, CommRing (F i)]

def along : Ultrafilter (J × ι) := V.bind fun j => U.map (fun i => (j,i))

theorem along_iff (p : J × ι → Prop) :
    (∀ᶠ t in along V U, p t) ↔ ∀ᶠ j in V, ∀ᶠ i in U, p (j,i) := Iff.rfl

def nest : Product (along V U) (fun t => F t.2) →+* Product V (fun _ => Product U F) :=
  Ideal.Quotient.lift _
    (assemble V (fun j => (mk U F).comp
      (Pi.ringHom (fun i => Pi.evalRingHom (fun t : J × ι => F t.2) (j,i))))) fun x h =>
    (zero_iff V _).mpr (((along_iff V U _).mp
      (show ∀ᶠ t in along V U, x t = 0 from h)).mono fun _ he => (zero_iff U _).mpr he)

theorem nest_mk (v : ∀ t : J × ι, F t.2) :
    nest V U F (mk (along V U) _ v) = mk V _ (fun j => mk U F (fun i => v (j,i))) := rfl

theorem nest_bijective : Function.Bijective (nest V U F) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨v,rfl⟩ := onto (along V U) _ x
    simp only [nest_mk,zero_iff,along_iff,imp_self]
  intro y
  obtain ⟨y,rfl⟩ := onto V (fun _ => Product U F) y
  choose v hv using fun j => onto U F (y j)
  exact ⟨mk (along V U) _ (fun t => v t.1 t.2),congrArg (mk V _) (funext hv)⟩

def iterated : Product (along V U) (fun t => F t.2) ≃+* Product V (fun _ => Product U F) :=
  RingEquiv.ofBijective (nest V U F) (nest_bijective V U F)

def Specializes {k E : Type} [Field k] [Field E] (g : k →+* E) :=
  ∀ {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (x : A →+* E), x.comp (algebraMap k A) = g →
      ∀ w : A, x w ≠ 0 → ∃ t : A →ₐ[k] k, t w ≠ 0

def diagonal (k : Type) [Field k] : k →+* Product V (fun _ => k) :=
  assemble V (fun _ => RingHom.id k)

theorem diagonal_specializes (k : Type) [Field k] : Specializes (diagonal V k) := by
  intro A _ _ _ x hx w hw
  obtain ⟨v,hv,ht⟩ := descend V (algebraMap k A)
    (RingHom.finiteType_algebraMap.mpr inferInstance) (fun _ => RingHom.id k) x hx
  rw [← hv,nonzero_iff] at hw
  obtain ⟨i,hi,t,he,h⟩ := (hw.and ht).exists
  rw [h] at hi
  exact ⟨⟨t,fun a => DFunLike.congr_fun he a⟩,hi⟩

end
end ConjectureE.Ultra
