import ConjectureE.SheafLift.AdjustSections

/-! # Gluing lifts over a smooth affine curve -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
open Infinitesimal NormalOpen
open scoped TensorProduct nonZeroDivisors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R A D E : Type} [CommRing R] [CommRing A] [CommRing D] [CommRing E]
    [Algebra R A] [Algebra R D] [Algebra R E]

/-- At most one point of the chart lies over the complement of D(u).
It lies over p and every residue there comes from A. -/
def OnePoint (p : PrimeSpectrum A) (u : A) (g : A →ₐ[R] D) : Prop :=
  ∀ P : Ideal D, P.IsPrime → g u ∈ P →
    P.comap g.toRingHom = p.asIdeal ∧
    (∀ Q : Ideal D, Q.IsPrime → g u ∈ Q → Q = P) ∧
    ∀ d : D, ∃ a : A, d - g a ∈ P

theorem OnePoint.ext [IsDomain E] [Algebra.Etale R D]
    {p : PrimeSpectrum A} {u : A} {g : A →ₐ[R] D} (h : OnePoint p u g)
    (l m : D →ₐ[R] E) (e : l.comp g = m.comp g)
    (P : Ideal E) [P.IsPrime] (hp : l (g u) ∈ P) : l = m := by
  obtain ⟨_,eq,hres⟩ := h (P.comap l.toRingHom) inferInstance hp
  have hm : m (g u) ∈ P := by rwa [show m (g u) = l (g u) from DFunLike.congr_fun e.symm u]
  have he := eq (P.comap m.toRingHom) inferInstance hm
  apply CurvePatch.equal_on_domain l m P
  intro d
  obtain ⟨a,ha⟩ := hres d
  have hb : d - g a ∈ P.comap m.toRingHom := he.symm ▸ ha
  change l (d - g a) ∈ P at ha
  change m (d - g a) ∈ P at hb
  rw [map_sub,show l (g a) = m (g a) from DFunLike.congr_fun e a] at ha
  rw [map_sub] at hb
  simpa only [sub_sub_sub_cancel_right] using P.sub_mem ha hb

variable [Algebra.Etale R A] {u : A} {M : Ab (space R)}
    {x : Sec M (test R (Localization.Away u))}

theorem patch_overlap [Algebra.Etale R E] [IsDomain E]
    {D : PrimeSpectrum A → CommRingCat.{0}} [∀ p, Algebra R (D p)] [∀ p, Algebra.Etale R (D p)]
    (g : ∀ p : PrimeSpectrum A, A →ₐ[R] D p) (h : ∀ p, OnePoint p u (g p))
    (y : ∀ p, Sec M (test R (D p))) (hy : ∀ p, Agree (g p) x (y p))
    {p q : PrimeSpectrum A} (l : D p →ₐ[R] E) (m : D q →ₐ[R] E)
    (e : l.comp (g p) = m.comp (g q)) :
    res M (arrow l) (y p) = res M (arrow m) (y q) := by
  by_cases hu : IsUnit ((l.comp (g p)) u)
  · let v := through (l.comp (g p)) hu
    exact ((hy p).compare l v (through_loc _ _).symm).trans
      ((hy q).compare m v (e.symm.trans (through_loc _ _).symm)).symm
  obtain ⟨P,hP,hg⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hu)
  have hp := (Ideal.span_singleton_le_iff_mem P).mp hg
  have hq := hp
  rw [e] at hq
  have he : p = q := by
    apply PrimeSpectrum.ext
    rw [← (h p (P.comap l.toRingHom) inferInstance hp).1,
      ← (h q (P.comap m.toRingHom) inferInstance hq).1,Ideal.comap_comap,Ideal.comap_comap]
    exact congrArg (fun t => P.comap t.toRingHom) e
  subst q
  rw [(h p).ext l m e P hp]

theorem glue_patches {k : Type} [Field k] (π : space R ⟶ space k) [Smooth π]
    {a : integers (space R) ⟶ two M}
    (x : Sec (one M) (test R (Localization.Away u)))
    (patch : ∀ p : PrimeSpectrum A,
      ∃ (B : CommRingCat.{0}) (_ : Algebra R B) (_ : Algebra.Etale R B)
        (g : A →ₐ[R] B) (y : Sec (one M) (test R B)),
        p ∈ Set.range (PrimeSpectrum.comap g.toRingHom) ∧ OnePoint p u g ∧
        Agree g x y ∧ atTest (last M) _ y = value a _) :
    Lifts M (value a (test R A)) := by
  choose D alg et g y hit h hy lift using patch
  let f := fun p => arrow (g p)
  have hc : Covers f := fun p => ⟨p,hit p⟩
  have he : ∀ ⦃W : (space R).Etale⦄ ⦃p q⦄ (l : W ⟶ test R (D p)) (m : W ⟶ test R (D q)),
      l ≫ f p = m ≫ f q → res (one M) l (y p) = res (one M) m (y q) := by
    intro W p q l m hlm
    apply eq_locally
    intro w
    obtain ⟨E,_,_,_,i,t,ht⟩ := domain_at π W w
    obtain ⟨b,hb⟩ := arrow_surjective (i ≫ l)
    obtain ⟨c,hc'⟩ := arrow_surjective (i ≫ m)
    refine ⟨test R E,i,t,ht,?_⟩
    rw [res_comp,res_comp,← hb,← hc']
    apply patch_overlap g h y hy
    apply arrow_injective
    change l ≫ arrow (g p) = m ≫ arrow (g q) at hlm
    rw [← arrow_comp,← arrow_comp,hb,hc',Category.assoc,Category.assoc,hlm]
  obtain ⟨s,hs⟩ := glue_cover f hc y he
  refine ⟨s,eq_cover f hc (fun p => ?_)⟩
  rw [← natural,hs,lift,res_value]

theorem glue_curve {k K : Type} [Field k] [Field K] (π : space R ⟶ space k) [Smooth π]
    [Ring.DimensionLEOne R] [IsNoetherianRing R]
    {a : integers (space R) ⟶ two (gm R)}
    (x : Sec (one (gm R)) (test R (Localization.Away u)))
    (hx : atTest (last (gm R)) _ x = value a _)
    (charts : ∀ p : PrimeSpectrum A, u ∈ p.asIdeal →
      ∃ (B : CommRingCat.{0}) (_ : IsDomain B) (_ : Algebra R B) (_ : Algebra.Etale R B)
        (f : A →ₐ[R] B) (β : B →+* K),
        Function.Surjective (β.comp f.toRingHom) ∧ RingHom.ker (β.comp f.toRingHom) = p.asIdeal ∧
        f u ≠ 0 ∧ Lifts (gm R) (value a (test R B))) :
    Lifts (gm R) (value a (test R A)) := by
  apply glue_patches π x
  intro p
  by_cases hp : u ∈ p.asIdeal
  · obtain ⟨B,_,_,_,f,β,hs,hk,hu,y,hy⟩ := charts p hp
    have hz : β (f u) = 0 := (show u ∈ RingHom.ker (β.comp f.toRingHom) from hk.symm ▸ hp)
    obtain ⟨b,γ,hγ,eq,t,ht,ag⟩ := shrink_lift f hu x y hx hy β hz
    let g := (loc R b).comp f
    have he : γ.comp g.toRingHom = β.comp f.toRingHom := RingHom.ext fun a => hγ (f a)
    have hker : (RingHom.ker γ).comap g.toRingHom = p.asIdeal := by
      change RingHom.ker (γ.comp g.toRingHom) = p.asIdeal
      rw [he,hk]
    refine ⟨.of (Localization.Away b),inferInstance,inferInstance,g,t,
      ⟨⟨RingHom.ker γ,RingHom.ker_isPrime γ⟩,PrimeSpectrum.ext hker⟩,?_,ag,ht⟩
    intro P hP h
    have e := eq P hP h
    subst P
    refine ⟨hker,eq,fun d => ?_⟩
    obtain ⟨a,ha⟩ := hs (γ d)
    refine ⟨a,?_⟩
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    exact ha.symm.trans (DFunLike.congr_fun he.symm a)
  · refine ⟨.of (Localization.Away u),inferInstance,inferInstance,loc R u,x,?_,?_,agree_self x,hx⟩
    · change p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away u)))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away u) u]
      exact hp
    · exact fun P hP h => (hP.ne_top (P.eq_top_of_isUnit_mem h (loc_unit R u))).elim

end
end ConjectureE.SheafLift
