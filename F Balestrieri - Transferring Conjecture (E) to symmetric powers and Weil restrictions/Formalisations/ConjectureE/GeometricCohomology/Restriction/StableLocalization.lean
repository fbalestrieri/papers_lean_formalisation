import ConjectureE.GeometricCohomology.Restriction.StableProjective

/-! # Extending differential stability across a principal localization -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

variable {k S T : Type} [CommRing k] [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
  [Algebra S T] [IsScalarTower k S T]

theorem clear_derivative [Algebra.FiniteType k S] (x : S) [IsLocalization.Away x T]
    (δ : Derivation k T T) :
    ∃ n : ℕ, ∀ a : S, ∃ b : S,
      algebraMap S T b = algebraMap S T x ^ n * δ (algebraMap S T a) := by
  classical
  let q := algebraMap S T
  choose v u hu using fun a : S => IsLocalization.Away.surj x (δ (q a))
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := k) (A := S)
  let n := s.sup v
  refine ⟨n,fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin k (s : Set S) := hs.symm ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    have hn : v a ≤ n := Finset.le_sup (f := v) ha
    refine ⟨x^(n-v a)*u a,?_⟩
    change q _ = q x ^ n * δ (q a)
    rw [map_mul,map_pow,← hu,mul_comm (δ _),← mul_assoc,← pow_add,Nat.sub_add_cancel hn]
  | algebraMap a =>
    exact ⟨0,by rw [map_zero,← IsScalarTower.algebraMap_apply,δ.map_algebraMap,mul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨a',ha⟩ := ha
    obtain ⟨b',hb⟩ := hb
    exact ⟨a'+b',by rw [map_add,ha,hb,map_add,map_add,mul_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a',ha⟩ := ha
    obtain ⟨b',hb⟩ := hb
    refine ⟨a*b'+b*a',?_⟩
    rw [map_add,map_mul,map_mul,hb,ha,map_mul,δ.leibniz,smul_eq_mul,smul_eq_mul]
    ring

theorem descend_derivative [Algebra.FiniteType k S] (x : S) [IsLocalization.Away x T]
    (hinj : Function.Injective (algebraMap S T)) (δ : Derivation k T T) :
    ∃ (n : ℕ) (D : Derivation k S S), ∀ a : S,
      algebraMap S T (D a) = algebraMap S T x ^ n * δ (algebraMap S T a) := by
  obtain ⟨n,h⟩ := clear_derivative x δ
  choose D hD using h
  let E : Derivation k S S :=
    { toFun := D
      map_add' := fun a b => hinj (by rw [hD,map_add,map_add,mul_add,map_add,hD,hD])
      map_smul' := fun c a => hinj (by
        rw [RingHom.id_apply,hD,Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply,
          δ.leibniz,δ.map_algebraMap,smul_zero,add_zero,smul_eq_mul,Algebra.smul_def,
          map_mul,hD,← IsScalarTower.algebraMap_apply]
        ring)
      map_one_eq_zero' := by
        change D 1 = 0
        apply hinj
        rw [hD,map_one,δ.map_one_eq_zero,mul_zero,map_zero]
      leibniz' := fun a b => by
        change D (a*b) = a • D b + b • D a
        apply hinj
        rw [hD,map_mul,δ.leibniz,map_add,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
          map_mul,map_mul,hD,hD]
        ring }
  exact ⟨n,E,hD⟩

theorem Stable.localization [Algebra.FiniteType k S]
    {J : Ideal S} (h : Stable k J) (x : S) [IsLocalization.Away x T]
    (hinj : Function.Injective (algebraMap S T)) :
    Stable k (J.map (algebraMap S T)) := by
  intro δ a ha
  obtain ⟨n,D,hD⟩ := descend_derivative x hinj δ
  let I := J.map (algebraMap S T)
  change a ∈ Submodule.span T (algebraMap S T '' (J : Set S)) at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b,hb,rfl⟩ := ha
    have H := Ideal.mem_map_of_mem (algebraMap S T) (h D b hb)
    rw [hD] at H
    obtain ⟨c,hc⟩ := ((IsLocalization.Away.algebraMap_isUnit x (S := T)).pow n).exists_left_inv
    have H' := I.mul_mem_left c H
    rwa [← mul_assoc,hc,one_mul] at H'
  | zero => rw [map_zero]; exact I.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact I.add_mem ha hb
  | smul b a ha h' =>
    rw [smul_eq_mul,δ.leibniz]
    exact I.add_mem (I.smul_mem _ h') (I.mul_mem_right _ ha)

end
end ConjectureE.GeometricCohomology.Lefschetz
