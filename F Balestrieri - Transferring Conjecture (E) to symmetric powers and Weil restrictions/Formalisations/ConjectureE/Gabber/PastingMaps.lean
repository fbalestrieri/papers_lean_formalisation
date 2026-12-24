import ConjectureE.Gabber.PastedModule

/-! # Base change and rank of the glued module -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open scoped TensorProduct
open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

namespace OpenPair
variable {x y : R}

namespace Datum
variable {u v : S} {D : Datum x y} {E : Datum u v} {σ : R →+* S}
    {a : D.M → E.M} {b : D.N → E.N} {f : D.glue → E.glue}

theorem cartesian (h : IsUnit (u+v)) {ex : σ x = u} {ey : σ y = v}
    (ha : Cartesian (change σ ex) a) (hb : Cartesian (change σ ey) b)
    (e : ∀ t, E.first (f t) = a (D.first t)) (e' : ∀ t, E.second (f t) = b (D.second t)) :
    Cartesian σ f := by
  have hc : Cartesian ((algebraMap S (Left u)).comp σ) (E.first ∘ f) := by
    rw [← change_comp σ ex,show E.first ∘ f = a ∘ D.first from funext e]
    exact ha.comp D.first_cart
  have hd : Cartesian ((algebraMap S (Left v)).comp σ) (E.second ∘ f) := by
    rw [← change_comp σ ey,show E.second ∘ f = b ∘ D.second from funext e']
    exact hb.comp D.second_cart
  refine Cartesian.reflect_pair h E.first_cart E.second_cart ⟨?_,?_⟩ hc hd
  · intro l m
    apply E.ext
    · rw [E.left_linear.add]; exact hc.lin.add l m
    · rw [E.right_linear.add]; exact hd.lin.add l m
  · intro r m
    apply E.ext
    · rw [E.left_linear.smul]; exact hc.lin.smul r m
    · rw [E.right_linear.smul]; exact hd.lin.smul r m

theorem bundle (D : Datum x y) (h : IsUnit (x+y)) {d : ℕ}
    [Module.Finite (Left x) D.M] [Module.Finite (Left y) D.N]
    [Projective (Left x) D.M] [Projective (Left y) D.N]
    (hm : ∀ p : PrimeSpectrum (Left x), rankAtStalk D.M p = d)
    (hn : ∀ p : PrimeSpectrum (Left y), rankAtStalk D.N p = d) :
    Module.Finite R D.glue ∧ Projective R D.glue ∧
      ∀ p : PrimeSpectrum R, rankAtStalk D.glue p = d := by
  obtain ⟨hf,hp⟩ := Cartesian.proj_pair h D.first_cart D.second_cart
  exact ⟨hf,hp,Cartesian.rank_pair h D.first_cart D.second_cart hm hn⟩

end Datum

end OpenPair

end
end ConjectureE.Gabber
