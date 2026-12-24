import ConjectureEGeometry.OrderedChartRestriction

/-! # Localization of invariant subalgebras

Inverting an invariant element commutes with taking fixed rings for a finite
group. Simultaneous clearing of denominators works even in the presence of
zero divisors.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u

theorem fixedAway {k B C G : Type*} [Field k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    [Fintype G] (f : B →ₐ[k] C) (P : Subalgebra k B) (Q : Subalgebra k C)
    (u : G → B →ₐ[k] B) (v : G → C →ₐ[k] C)
    (p : ∀ b, b ∈ P ↔ ∀ g, u g b = b) (q : ∀ c, c ∈ Q ↔ ∀ g, v g c = c)
    (comm : ∀ g b, v g (f b) = f (u g b))
    (l : P →ₐ[k] Q) (base : ∀ b : P, (l b).val = f b.val) (d : P)
    (localization : letI := f.toRingHom.toAlgebra; IsLocalization.Away d.val C) :
    letI := l.toRingHom.toAlgebra; IsLocalization.Away d Q := by
  letI := f.toRingHom.toAlgebra
  letI : IsLocalization.Away d.val C := localization
  letI := l.toRingHom.toAlgebra
  have hd (g : G) : v g (f d.val) = f d.val := (comm g _).trans ((congrArg f) ((p _).mp d.property g))
  have unit : IsUnit (f d.val) := IsLocalization.Away.algebraMap_isUnit d.val
  apply IsLocalization.Away.mk
  · obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp unit
    have mem : b ∈ Q := (q _).mpr (fun g => unit.mul_left_cancel (by
      calc
        f d.val * v g b = v g (f d.val * b) := by rw [map_mul, hd]
        _ = 1 := by rw [hb, map_one]
        _ = f d.val * b := hb.symm))
    exact isUnit_iff_exists_inv.mpr ⟨⟨b, mem⟩, Subtype.ext ((congrArg (· * b) (base d)).trans hb)⟩
  · intro y
    obtain ⟨n, b, eq⟩ := IsLocalization.Away.surj d.val y.val
    change y.val * f d.val ^ n = f b at eq
    have equal (g : G) : f (u g b) = f b := by
      rw [← comm, ← eq, map_mul, map_pow, hd, (q _).mp y.property g]
    choose m exponent using fun g => IsLocalization.Away.exists_of_eq (S := C) d.val (equal g)
    let M := Finset.univ.sup m
    have clear (g : G) : d.val ^ M * u g b = d.val ^ M * b := by
      have le : m g ≤ M := Finset.le_sup (f := m) (Finset.mem_univ g)
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le le
      rw [hw, add_comm, pow_add, mul_assoc, mul_assoc, exponent]
    let num : P := ⟨d.val ^ M * b, (p _).mpr fun g => by rw [map_mul, map_pow, (p _).mp d.property g, clear]⟩
    refine ⟨n + M, num, Subtype.ext ?_⟩
    change y.val * (l d).val ^ (n + M) = (l num).val
    rw [base, base, pow_add, ← mul_assoc, eq]
    change f b * f d.val ^ M = f (d.val ^ M * b)
    rw [map_mul, map_pow, mul_comm]
  · intro b c eq
    have e : f b.val = f c.val := (base b).symm.trans ((congrArg Subtype.val eq).trans (base c))
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := C) d.val e
    exact ⟨n, Subtype.ext hn⟩

end
end ConjectureEGeometry.AffineSymmetricPower
