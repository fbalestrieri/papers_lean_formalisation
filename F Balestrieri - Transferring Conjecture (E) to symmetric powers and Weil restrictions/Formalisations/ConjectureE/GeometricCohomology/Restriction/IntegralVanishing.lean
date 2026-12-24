import ConjectureE.GeometricCohomology.Restriction.FiniteCohomology
import ConjectureE.GeometricCohomology.Restriction.PrimeDetect

/-! # Recovering integral vanishing by reduction modulo primes -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Node.Cohomology
variable {K L : Type} [CommRing K] [CommRing L]
    {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n a b : ℕ}
    {X Y : TopCat.{0}}

attribute [local instance high] Submodule.module Submodule.Quotient.module

def modP (p : ℕ) : ℤ →ₗ[ℤ] ZMod p := (Int.castRingHom (ZMod p)).toIntAlgHom.toLinearMap

theorem divisible {M : Type} [AddCommGroup M] [inst : Module ℤ M] {p : ℕ} (hp : 0 < p)
    (x : M →ₗ[ℤ] ℤ) (hx : (modP p).comp x = 0) : ∃ y : M →ₗ[ℤ] ℤ, (p : ℤ) • y = x := by
  cases Subsingleton.elim (AddCommGroup.toIntModule M) inst
  have he (z : M) : (p : ℤ) ∣ x z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (DFunLike.congr_fun hx z)
  choose g hg using he
  have hn : (p : ℤ) ≠ 0 := by positivity
  let y : M →ₗ[ℤ] ℤ :=
    { toFun := g
      map_add' := by
        intro a b
        apply mul_left_cancel₀ hn
        rw [← hg,map_add,hg a,hg b,mul_add]
      map_smul' := by
        intro a b
        apply mul_left_cancel₀ hn
        rw [← hg,map_smul,hg b]
        exact mul_left_comm _ _ _ |>.symm }
  exact ⟨y,LinearMap.ext fun z => (hg z).symm⟩

theorem cohomology_divisible [Module.Projective ℤ (C.X n)] {p : ℕ} (hp : p.Prime)
    (h : Subsingleton (H C (ZMod p) (n+1))) (u : H C ℤ (n+1)) :
    ∃ v, (p : ℤ) • v = u := by
  obtain ⟨x,rfl⟩ := (boundaries _ _ _).mkQ_surjective u
  have hd : d C ℤ _ _ x.val = 0 := x.property
  let z : cocycles C (ZMod p) (n+1) :=
    ⟨(modP p).comp x.val,show (modP p).comp (d C ℤ _ _ x.val) = 0 from
      by rw [hd,LinearMap.comp_zero]⟩
  obtain ⟨y,hy⟩ := (cls_zero z).mp (Subsingleton.elim _ _)
  change Cochain C (ZMod p) n at y
  obtain ⟨a,ha⟩ := Module.projective_lifting_property (modP p) y
    (fun t => ZMod.intCast_surjective t)
  have e : (modP p).comp (x.val - d C ℤ n (n+1) a) = 0 := by
    rw [LinearMap.comp_sub,sub_eq_zero]
    change z.val = d C (ZMod p) n (n+1) ((modP p).comp a)
    rw [ha]
    exact hy.symm
  obtain ⟨b,hb⟩ := divisible hp.pos _ e
  have hp0 := hp.pos
  have hc : d C ℤ (n+1) (n+2) b = 0 := by
    have H := congrArg (d C ℤ (n+1) (n+2)) hb
    rw [map_smul,map_sub,hd,d_d,sub_zero] at H
    exact (smul_eq_zero.mp H).resolve_left (by positivity)
  let v : cocycles C ℤ (n+1) := ⟨b,hc⟩
  have H : (p : ℤ) • v = x - intoCycles C ℤ (n+1) a := Subtype.ext hb
  refine ⟨cls v,?_⟩
  change (p : ℤ) • cls v = cls x
  rw [cls,← map_smul,H,map_sub,sub_eq_self]
  exact (cls_zero _).mpr ⟨a,rfl⟩

theorem cohomology_zero_of_prime [Module.Projective ℤ (C.X n)]
    [Module.Projective ℤ (C.X (n-1))]
    [Module.Finite ℤ (homology C n)] [Module.Finite ℤ (homology C (n+1))]
    (h : ∀ p : ℕ, p.Prime → Subsingleton (H C (ZMod p) (n+1))) :
    Subsingleton (H C ℤ (n+1)) := by
  haveI : Module.Projective ℤ (C.X (n+1-1)) := by rw [Nat.add_sub_cancel]; infer_instance
  haveI := homology_zero_of_prime h
  haveI := finite_cohomology (C := C) (n := n)
  rcases subsingleton_or_nontrivial (H C ℤ (n+1)) with hs|hn
  · exact hs
  obtain ⟨p,hp,q,hq⟩ := prime_quotient (H C ℤ (n+1))
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := hq 1
  obtain ⟨v,rfl⟩ := cohomology_divisible hp (h p hp) u
  exfalso
  apply zero_ne_one (α := ZMod p)
  rw [q.map_smul,show (p : ℤ) • q v = 0 by simp [zsmul_eq_mul]] at hu
  exact hu

end
end ConjectureE.GeometricCohomology.Lefschetz
