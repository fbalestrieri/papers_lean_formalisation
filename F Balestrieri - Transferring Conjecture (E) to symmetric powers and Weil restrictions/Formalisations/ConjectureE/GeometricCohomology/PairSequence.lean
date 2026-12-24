import ConjectureE.GeometricCohomology.RelativeCochains

/-! # Low-degree cohomology exact sequences for the vanishing pair -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Cohomology

open CategoryTheory AlgebraicTopology

variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}

variable {f : C ⟶ D}

/-- Surjectivity on cohomology and on cochains one degree lower
gives actual cocycle extensions. -/
theorem extend_cycle (h : Function.Surjective (res f K (n-1)))
    (hs : Function.Surjective (pull f K n)) (x : cocycles C K n) :
    ∃ y : cocycles D K n, res f K n y.val = x.val := by
  obtain ⟨z,hz⟩ := hs (cls x)
  obtain ⟨y,rfl⟩ := (boundaries D K n).mkQ_surjective z
  have he : cls (x - cycleMap f (RingHom.id K) n y) = 0 := by
    rw [cls,map_sub,sub_eq_zero]
    exact hz.symm
  obtain ⟨b,hb⟩ := (cls_zero _).mp he
  obtain ⟨a,rfl⟩ := h b
  refine ⟨y + intoCycles D K n a,?_⟩
  change res f K n (y.val + d D K (n-1) n a) = x.val
  change d C K (n-1) n (res f K (n-1) a) = x.val - res f K n y.val at hb
  rw [map_add,show res f K n (d D K (n-1) n a) = _ from (d_map f (RingHom.id K) a n).symm]
  exact (sub_eq_iff_eq_add'.mp hb.symm).symm

theorem forgetRel_injective (h : Function.Surjective (res f K (n-1)))
    (hs : Function.Surjective (pull f K n)) :
    Function.Injective (forgetRel f K (n+1)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,rfl⟩ := (rBoundaries f K (n+1)).mkQ_surjective z
  have hr := (cls_zero ⟨x.val,x.property.1⟩).mp hz
  rw [Nat.add_sub_cancel] at hr
  obtain ⟨y,hy⟩ := hr
  have hcy : d C K n (n+1) (res f K n y) = 0 := by
    rw [res,d_map,hy]
    exact x.property.2
  obtain ⟨u,hu⟩ := extend_cycle h hs ⟨_,hcy⟩
  apply (rCls_zero x).mpr
  refine ⟨y-u.val,?_,?_⟩
  · rw [map_sub,sub_eq_zero]
    exact hu.symm
  · change d D K n (n+1) (y-u.val) = x.val
    rw [map_sub,hy,show d D K n (n+1) u.val = 0 from u.property,sub_zero]

theorem relative_one (h : Function.Surjective (res f K 0))
    (hs : Function.Surjective (pull f K 0)) [Subsingleton (H D K 1)] :
    Subsingleton (Relative f K 1) :=
  Function.Injective.subsingleton (forgetRel_injective (n := 0) h hs)

end Node.Cohomology

end
end ConjectureE.GeometricCohomology
