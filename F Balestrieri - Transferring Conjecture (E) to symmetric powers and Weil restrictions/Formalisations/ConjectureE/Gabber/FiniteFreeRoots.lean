import ConjectureE.CurveMap.OpenMonogenic

/-! # Finite free splitting extensions of arbitrary commutative rings -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Every root in a field over the extension comes from a root upstairs. -/
def AllRoots (f : R →+* S) (p : R[X]) : Prop :=
  ∀ (K : Type) [Field K] (g : S →+* K) (x : K), p.eval₂ (g.comp f) x = 0 →
    ∃ b : S, p.eval₂ f b = 0 ∧ g b = x

theorem AllRoots.comp {f : R →+* S} {p : R[X]} (h : AllRoots f p) (e : S →+* T) :
    AllRoots (e.comp f) p := by
  intro K _ g x hx
  obtain ⟨b,hb,he⟩ := h K (g.comp e) x hx
  refine ⟨e b,?_,he⟩
  rw [← eval₂_map,eval₂_at_apply,eval_map,hb,map_zero]

theorem AllRoots.of_map {f : R →+* S} {e : S →+* T} {p : R[X]}
    (h : AllRoots e (p.map f)) : AllRoots (e.comp f) p := by
  intro K _ g x hx
  obtain ⟨b,hb,he⟩ := h K g x (by rw [eval₂_map]; exact hx)
  exact ⟨b,by rwa [← eval₂_map],he⟩

theorem AllRoots.of_linear {e : R →+* S} {p q : R[X]} {a : R}
    (h : AllRoots e q) (he : (X - C a) * q = p) : AllRoots e p := by
  subst p
  intro K _ g x hx
  rw [eval₂_mul,eval₂_sub,eval₂_X,eval₂_C,mul_eq_zero,sub_eq_zero] at hx
  rcases hx with rfl | hx
  · exact ⟨e a,by rw [eval₂_mul,eval₂_sub,eval₂_X,eval₂_C,sub_self,zero_mul],rfl⟩
  · obtain ⟨b,hb,he⟩ := h K g x hx
    exact ⟨b,by rw [eval₂_mul,hb,mul_zero],he⟩

theorem finite_free_roots {R : Type} [CommRing R] [Nontrivial R] (p : R[X]) (hp : p.Monic) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B), Nontrivial B ∧
      Module.Finite R B ∧ Module.Free R B ∧ AllRoots (algebraMap R B) p := by
  by_cases h : p.natDegree = 0
  · refine ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
    intro K _ g x hx
    have hc : p.coeff 0 = 1 := by rw [← h]; exact hp
    rw [eq_C_of_natDegree_eq_zero h,hc,eval₂_C,map_one] at hx
    exact (one_ne_zero hx).elim
  · let A := AdjoinRoot p
    let a : A := AdjoinRoot.root p
    let f := algebraMap R A
    let b := AdjoinRoot.powerBasisAux' hp
    haveI : Nontrivial A := ⟨⟨_,_,b.ne_zero ⟨0,Nat.pos_of_ne_zero h⟩⟩⟩
    haveI : Module.Free R A := Module.Free.of_basis b
    haveI : Module.Finite R A := Module.Finite.of_basis b
    let q := p.map f /ₘ (X - C a)
    have hq : (X - C a) * q = p.map f :=
      mul_divByMonic_eq_iff_isRoot.mpr (AdjoinRoot.isRoot_root p)
    have hm : q.Monic := (monic_X_sub_C a).of_mul_monic_left (hq.symm ▸ hp.map f)
    have hlt : q.natDegree < p.natDegree := by
      unfold q
      rw [natDegree_divByMonic _ (monic_X_sub_C a),
        hp.natDegree_map,natDegree_X_sub_C]
      omega
    obtain ⟨B,hB,hA,hN,hF,hL,hs⟩ := finite_free_roots q hm
    letI thisAlgebra : Algebra R B := ((algebraMap A B).comp f).toAlgebra
    haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (R := R) (S := A) (A := B) rfl
    exact ⟨B,hB,thisAlgebra,hN,Module.Finite.trans A B,Module.Free.trans (S := A),
      AllRoots.of_map (e := algebraMap A B) (f := f) (hs.of_linear hq)⟩
termination_by p.natDegree

theorem finite_free_family [Nontrivial R] {ι : Type*} (p : ι → R[X]) (hp : ∀ i, (p i).Monic)
    (s : Finset ι) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B), Nontrivial B ∧
      Module.Finite R B ∧ Module.Free R B ∧ ∀ i ∈ s, AllRoots (algebraMap R B) (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨A,hA,hR,hN,hF,hL,hs⟩ := ih
    let f := algebraMap R A
    obtain ⟨B,hB,hAB,hM,hG,hP,ht⟩ := finite_free_roots _ ((hp i).map f)
    letI alg : Algebra R B := ((algebraMap A B).comp f).toAlgebra
    haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (R := R) (S := A) (A := B) rfl
    refine ⟨B,hB,alg,hM,Module.Finite.trans A B,Module.Free.trans (S := A),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact AllRoots.of_map (e := algebraMap A B) (f := f) ht
    · exact (hs j hj).comp (algebraMap A B)

end
end ConjectureE.Gabber
