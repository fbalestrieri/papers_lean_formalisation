import ConjectureE.Ultra.UltraAffine

/-! # Transfer of the compatible affine points in a cyclic diagram -/

open Filter MvPolynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {ι k A B : Type} [Field k] [CommRing A] [CommRing B]
    (U : Ultrafilter ι) {L : ι → Type} [∀ i, CommRing (L i)]

variable {C : Type} [CommRing C]

/-- A point with a prescribed projection and prescribed conjugacy
between two further projections descends through a finite presentation. -/
theorem descend_pair (a : k →+* A) (b : k →+* B) (c : k →+* C)
    (fa : a.FiniteType) (fb : b.FiniteType) (fc : c.FiniteType)
    (d : B →+* A) (l r : C →+* A)
    (hd : d.comp b = a) (hl : l.comp c = a) (hr : r.comp c = a)
    (j : ∀ i, k →+* L i) (x : ∀ i, B →+* L i) (σ : ∀ i, L i →+* L i)
    (hx : ∀ i, (x i).comp b = j i) (hσ : ∀ i, (σ i).comp (j i) = j i)
    (z : A →+* Product U L) (hz : z.comp d = assemble U x)
    (ez : z.comp r = (map U σ).comp (z.comp l)) :
    ∀ᶠ i in U, ∃ t : A →+* L i, t.comp d = x i ∧
      t.comp r = (σ i).comp (t.comp l) := by
  have ha : z.comp a = assemble U j := by
    rw [← hd,← RingHom.comp_assoc,hz]
    apply RingHom.ext
    intro w
    exact congrArg (mk U L) (funext fun i => DFunLike.congr_fun (hx i) w)
  obtain ⟨v,hv,ev⟩ := descend U a fa j z ha
  obtain ⟨S,hS⟩ := tests b fb
  obtain ⟨T,hT⟩ := tests c fc
  have ed : ∀ᶠ i in U, ∀ w ∈ S, v i (d w) = x i w :=
    eventual_test U S (fun i w => v i (d w)) (fun i w => x i w)
      fun w => (hv (d w)).trans (DFunLike.congr_fun hz w)
  have ep : ∀ᶠ i in U, ∀ w ∈ T, v i (r w) = σ i (v i (l w)) := by
    refine eventual_test U T (fun i w => v i (r w)) (fun i w => σ i (v i (l w))) fun w => ?_
    exact (hv _).trans ((DFunLike.congr_fun ez w).trans (congrArg (map U σ) (hv (l w)).symm))
  filter_upwards [ev,ed,ep] with i hi ei pi
  obtain ⟨t,ht,et⟩ := hi
  refine ⟨t,hS _ _ ?_ ?_,hT _ _ ?_ ?_⟩
  · rw [RingHom.comp_assoc,hd,ht,hx]
  · intro w hw
    exact (et _).symm.trans (ei w hw)
  · rw [RingHom.comp_assoc,hr,ht,RingHom.comp_assoc,RingHom.comp_assoc,hl,ht,hσ]
  · intro w hw
    exact (et _).symm.trans ((pi w hw).trans (congrArg (σ i) (et _)))

end
end ConjectureE.Ultra
