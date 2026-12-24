import ConjectureE.Gabber.ClearMorphisms

/-! # Obtaining the patches from hyperplane complements -/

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

namespace Scale
variable (D : Scale z W)

variable {k : Type} [Field k] (p : X ⟶ space k) [LocallyOfFiniteType p] [CompactSpace X]
    [IsSeparated p]

include p in
theorem extend (hd : D.Cuts) (hw : IsAffineOpen W) (hf : F.Coherent) (hh : H.Coherent)
    (f : (F.restrict (le_top : W ≤ ⊤)).Hom (H.restrict le_top)) (i : V ≤ W)
    (h : ∀ a : Point z W, a.P.Inside V → Function.Bijective (f.app a)) :
    ∃ (E : Twisted z ⊤ r) (g : E.Hom H), E.Coherent ∧
      (∀ {U : X.Opens} {m : ℕ}, (F.restrict (le_top : U ≤ ⊤)).Bundle m →
        (E.restrict (le_top : U ≤ ⊤)).Bundle m) ∧ g.BijectiveOn V := by
  let L := PullOpen.affine p hw
  let v := (L.pushHom ⊤ f).comp (L.unit F le_top)
  obtain ⟨E,g,he,hu,hg⟩ := D.clear p hd (L.unit H le_top) (L.unit_bijective H le_top) v hf hh
  refine ⟨E,g,he,hu,fun a ha => ?_⟩
  have hw' : a.P.Inside W := fun t => i (ha t)
  exact hg a hw' ((h (L.pt a) (ha.restrict (L.inc a.P))).comp (L.unit_bijective F le_top a hw'))

end Scale

def AffineCuts (z : Representative X n) : Prop :=
  ∀ T : Set X, T.Finite → ∃ (W : X.Opens) (D : Scale z W), IsAffineOpen W ∧ T ⊆ W ∧ D.Cuts

theorem Batch.of_cuts {k : Type} [Field k] (p : X ⟶ space k) [LocallyOfFiniteType p]
    [CompactSpace X] [IsSeparated p] (h : AffineCuts z)
    {d l : ℕ} (e : n ∣ l) (B : Batch z d (l+1)) : B.Patches e := by
  intro i T ht hi
  obtain ⟨W,D,hw,hT,hd⟩ := h T ht
  obtain ⟨V,f,hv,hl,ho,hf⟩ := B.affine_map e p i hw ht hT hi
  obtain ⟨E,g,he,hu,hg⟩ := D.extend p hd hw (B.coherent_source i)
    (B.coherent_target e) f hl hf
  exact ⟨V,⟨⟨E,he,hu (B.bundle_source i),fun j hj t h' =>
    B.mem_other.mp (ho h') j hj,g,hg⟩⟩,hv⟩

theorem bundle_of_cuts {k : Type} [Field k] [Infinite k] [IrreducibleSpace X]
    (p : X ⟶ space k) [Smooth p] (hp : ProjectiveOver p)
    (z : Representative X n) (hn : 0 < n) (h : AffineCuts z) :
    HasBundle z ⊤ := by
  haveI := hp.proper _
  haveI := QuasiCompact.compactSpace_of_compactSpace p
  exact bundle_of_patches p hp z hn (Batch.of_cuts p h)

end Twist

end
end ConjectureE.Gabber
