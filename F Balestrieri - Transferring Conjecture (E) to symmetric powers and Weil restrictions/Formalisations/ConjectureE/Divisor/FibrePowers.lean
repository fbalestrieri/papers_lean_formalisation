import ConjectureE.Divisor.PowersAlongSection

/-! # Divisibility of local rational equations from a fibre and a section -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder
open scoped nonZeroDivisors
namespace ConjectureE.Divisor
open CurveMap Infinitesimal SheafLift UniqueFactorizationMonoid
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}}

variable [IsIntegral X] [IsIntegral Y]
    [∀ t : X, UniqueFactorizationMonoid (X.presheaf.stalk t)]
    [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    {m n : ℕ}

def Datum (D : X → X.functionFieldˣ) : Prop :=
  ∀ ⦃x t : X⦄, t ⤳ x → D x / D t ∈ Regular t

variable {D : X → X.functionFieldˣ} (hd : Datum D)

omit [∀ t : X, UniqueFactorizationMonoid (X.presheaf.stalk t)] in
theorem Datum.power_iff (hd : Datum D) {x t : X} (h : t ⤳ x) :
    Power n t (D x) ↔ Power n t (D t) := by
  constructor
  · intro hx
    simpa only [div_div_cancel] using hx.div (power_of_regular (hd h) n)
  · intro ht
    simpa only [div_mul_cancel] using (power_of_regular (hd h) n).mul ht

omit [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)] in
include hd in
theorem horizontal (f : X ⟶ Y)
    (hg : ∀ t : X, f t = genericPoint Y → Power (m+1) t (D t)) {x : X}
    {r : X.presheaf.stalk x} (hr : Reduced m x (D x) r)
    (p : X.presheaf.stalk x) (hp : Prime p) (e : p ∣ r) :
    f (primePoint hp) ≠ genericPoint Y := by
  intro H
  exact (prime_nonunit hp r).mpr e ((hr.spec (prime_spec hp)).unit
    ((hd.power_iff (prime_spec hp)).mpr (hg _ H)))

include hd in
theorem at_section (s : Y ⟶ X) (f : X ⟶ Y)
    [IntegralOverDivisors f] [IsDominant f] (hs : s ≫ f = 𝟙 Y)
    (hg : ∀ t : X, f t = genericPoint Y → Power (m+1) t (D t))
    (ha : ∀ y : Y, Along s (m+1) y (D (s y))) {y : Y} (hy : CodimOne y) :
    Power (m+1) (s y) (D (s y)) := by
  obtain ⟨r,hr⟩ := reduce m _ (D (s y))
  obtain ⟨u,z,hz⟩ := (ha y).detect hr
  exact hr.of_unit (section_detect s f hs hy hr.1 (horizontal hd f hg hr) u z hz)

include hd in
theorem everywhere (s : Y ⟶ X) (f : X ⟶ Y)
    [IntegralOverDivisors f] [IsDominant f] [Flat f] (hs : s ≫ f = 𝟙 Y)
    (hn : 0 < n) (hg : ∀ t : X, f t = genericPoint Y → Power n t (D t))
    (ha : ∀ y : Y, Along s n y (D (s y))) (x : X) : Power n x (D x) := by
  obtain _|m := n
  · omega
  obtain ⟨r,hr⟩ := reduce m x (D x)
  apply hr.of_unit
  by_contra hu
  obtain ⟨p,hp,e⟩ := WfDvdMonoid.exists_irreducible_factor hu (Support.power_free_ne_zero hr.1)
  have h := irreducible_iff_prime.mp hp
  have H := horizontal hd f hg hr p h e
  have ht := prime_codim h
  have hs' := at_section hd s f hs hg ha (ht.image f H)
  have g : primePoint h ⤳ s (f (primePoint h)) :=
    ht.over_divisor f (ht.image f H) _ (congrArg (fun u : Y ⟶ Y => u (f (primePoint h))) hs)
  have hg' := (hd.power_iff g).mp (hs'.spec g)
  exact (prime_nonunit h r).mpr e ((hr.spec (prime_spec h)).unit
    ((hd.power_iff (prime_spec h)).mpr hg'))

end
end ConjectureE.Divisor
