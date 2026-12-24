import ConjectureE.Ultra.UltraFiniteFields

/-! # Sections of a family of ring maps defined almost everywhere -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {ι : Type} (U : Ultrafilter ι) {F R : ι → Type} [∀ i, CommRing (F i)] [∀ i, CommRing (R i)]

theorem sections (j : ∀ i, F i →+* R i) (w : ∀ i, R i)
    (h : ∀ᶠ i in U, ∃ f : R i →+* F i, f.comp (j i) = RingHom.id (F i) ∧ f (w i) ≠ 0) :
    ∃ g : Product U R →+* Product U F, g.comp (map U j) = RingHom.id (Product U F) ∧
      g (mk U R w) ≠ 0 := by
  obtain ⟨f,hf⟩ := choose_eventually U (A := fun i => R i → F i)
    (p := fun i a => ∃ g : R i →+* F i, a = ⇑g ∧
      g.comp (j i) = RingHom.id (F i) ∧ g (w i) ≠ 0)
    (h.mono fun _ ⟨g,e,hg⟩ => ⟨g,g,rfl,e,hg⟩)
  let a : (∀ i, R i) →+* Product U F := {
    toFun := fun x => mk U F (fun i => f i (x i))
    map_one' := by
      rw [← map_one (mk U F),eq_iff]
      filter_upwards [hf] with i hi
      obtain ⟨g,e,_⟩ := hi
      rw [e]
      exact map_one g
    map_zero' := by
      rw [zero_iff]
      filter_upwards [hf] with i hi
      obtain ⟨g,e,_⟩ := hi
      rw [e]
      exact map_zero g
    map_add' := fun x y => by
      rw [← map_add,eq_iff]
      filter_upwards [hf] with i hi
      obtain ⟨g,e,_⟩ := hi
      simp only [Pi.add_apply,e,map_add]
    map_mul' := fun x y => by
      rw [← map_mul,eq_iff]
      filter_upwards [hf] with i hi
      obtain ⟨g,e,_⟩ := hi
      simp only [Pi.mul_apply,e,map_mul] }
  have ha (x) (hx : x ∈ nullIdeal U R) : a x = 0 := by
    refine (zero_iff U F).mpr ?_
    filter_upwards [hf,show ∀ᶠ i in U, x i = 0 from hx] with i hi hxi
    obtain ⟨g,e,_⟩ := hi
    rw [e,hxi,map_zero]
  let g := Ideal.Quotient.lift (nullIdeal U R) a ha
  refine ⟨g,RingHom.ext fun x => ?_,?_⟩
  · obtain ⟨x,rfl⟩ := onto U F x
    change mk U F (fun i => f i (j i (x i))) = mk U F x
    apply (eq_iff U F).mpr
    filter_upwards [hf] with i hi
    obtain ⟨t,e,ht,_⟩ := hi
    rw [e]
    exact DFunLike.congr_fun ht (x i)
  · change mk U F (fun i => f i (w i)) ≠ 0
    apply (nonzero_iff U F).mpr
    filter_upwards [hf] with i hi
    obtain ⟨t,e,_,ht⟩ := hi
    rw [e]
    exact ht

theorem outside_pair {x y w : ∀ i, R i}
    (h : mk U R w ∉ Ideal.span {mk U R x,mk U R y}) :
    ∀ᶠ i in U, w i ∉ Ideal.span {x i,y i} := by
  by_contra hn
  rw [not_eventually,Ultrafilter.frequently_iff_eventually] at hn
  have hex : ∀ᶠ i in U, ∃ t : R i × R i, t.1 * x i + t.2 * y i = w i := by
    filter_upwards [hn] with i hi
    obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp (not_not.mp hi)
    exact ⟨(a,b),he⟩
  obtain ⟨t,ht⟩ := choose_eventually U hex
  apply h
  apply Ideal.mem_span_pair.mpr
  refine ⟨mk U R (fun i => (t i).1),mk U R (fun i => (t i).2),?_⟩
  rw [← map_mul,← map_mul,← map_add,eq_iff]
  exact ht

end
end ConjectureE.Ultra
