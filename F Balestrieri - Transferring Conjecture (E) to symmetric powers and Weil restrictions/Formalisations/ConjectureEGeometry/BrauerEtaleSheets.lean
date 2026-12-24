import ConjectureEGeometry.BrauerEtaleSplitting

/-! # Refining the sheets of a finite étale cover

A finite tuple of étale neighborhoods has a common refinement over a
specified point. After any such refinement a split finite étale cover
remains a coproduct, and its individual inclusions commute with pullback.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A point common to the bases of finitely many étale neighborhoods has a
simultaneous étale refinement, even when the chosen residue fields differ. -/
theorem commonEtaleNeighborhood {W : Scheme.{u}} (w : W) {ι : Type u} [Finite ι]
    (T : ι → Scheme.{u}) (g : ∀ i, T i ⟶ W) (hg : ∀ i, Etale (g i))
    (t : ∀ i, T i) (h : ∀ i, g i (t i) = w) :
    ∃ (V : Scheme.{u}) (a : V ⟶ W) (v : V), Etale a ∧ a v = w ∧
      ∀ i, ∃ b : V ⟶ T i, b ≫ g i = a := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  have work (s : Finset ι) : ∃ (V : Scheme.{u}) (a : V ⟶ W) (v : V), Etale a ∧ a v = w ∧
      ∀ i ∈ s, ∃ b : V ⟶ T i, b ≫ g i = a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨W, 𝟙 _, w, inferInstance, rfl, by simp⟩
    | insert i s _ ih =>
      obtain ⟨V, a, v, ha, hv, old⟩ := ih
      letI := hg i
      letI : Etale (pullback.fst a (g i)) := MorphismProperty.pullback_fst _ _ inferInstance
      obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback a (g i)) v (t i) (hv.trans (h i).symm)
      refine ⟨_, pullback.fst a (g i) ≫ a, z, inferInstance, (congrArg (a ·) hz).trans hv, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨pullback.snd a (g j), pullback.condition.symm⟩
      · obtain ⟨b, hb⟩ := old j hj
        exact ⟨pullback.fst a _ ≫ b, by rw [Category.assoc, hb]⟩
  simpa only [Finset.mem_univ, true_implies] using work Finset.univ

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {W : Y.Etale} (c : SplitEtaleChart f W)
namespace SplitEtaleChart
abbrev Label := ULift.{u} (Fin c.rank)

def inclusion (j : c.Label) : W.left ⟶ pullback W.hom f := Sigma.ι (fun _ : c.Label => W.left) j ≫ c.iso.hom

@[simp, reassoc] theorem inclusion_fst (j : c.Label) : c.inclusion f j ≫ pullback.fst W.hom f = 𝟙 _ := by
  simpa only [inclusion, Category.assoc] using c.sheet j

abbrev evaluate (j : c.Label) := c.inclusion f j ≫ pullback.snd W.hom f

def chart (j : c.Label) : X.Etale := by
  haveI : IsOpenImmersion (c.inclusion f j) := by unfold inclusion; infer_instance
  letI : Etale (pullback.snd W.hom f) := MorphismProperty.pullback_snd _ _ W.prop
  exact MorphismProperty.Over.mk ⊤ (c.evaluate f j) (inferInstanceAs (Etale (c.inclusion f j ≫ pullback.snd W.hom f)))

def chartMap (j : c.Label) : c.chart f j ⟶ (etaleBaseChange f).obj W := MorphismProperty.Over.homMk (c.inclusion f j) rfl

variable {V : Y.Etale} (a : V ⟶ W)

def restrictedChart (j : c.Label) : X.Etale := by
  haveI : Etale a.left := MorphismProperty.of_postcomp (@Etale) (W' := @Etale) a.left W.hom W.prop (by rw [MorphismProperty.Over.w a]; exact V.prop)
  exact MorphismProperty.Over.mk ⊤ (a.left ≫ (c.chart f j).hom) inferInstance

def restriction (j : c.Label) : c.restrictedChart f a j ⟶ c.chart f j := MorphismProperty.Over.homMk a.left rfl

def liftSheet (j : c.Label) : V.left ⟶ pullback V.hom f := pullback.lift (𝟙 _) (a.left ≫ c.evaluate f j) (by
  simp only [evaluate, Category.assoc, ← pullback.condition, inclusion_fst_assoc, Category.id_comp, CategoryTheory.MorphismProperty.Over.w])

def liftedMap (j : c.Label) : c.restrictedChart f a j ⟶ (etaleBaseChange f).obj V :=
  MorphismProperty.Over.homMk (c.liftSheet f a j) (pullback.lift_snd _ _ _)

@[reassoc] theorem liftSheet_natural (j : c.Label) : c.liftSheet f a j ≫ ((etaleBaseChange f).map a).left = a.left ≫ c.inclusion f j := by
  apply pullback.hom_ext
  · rw [Category.assoc, ← (etaleBaseChange_square f a).w, ← Category.assoc, liftSheet, pullback.lift_fst,
      Category.id_comp, Category.assoc, inclusion_fst, Category.comp_id]
  · change c.liftSheet f a j ≫ ((etaleBaseChange f).map a).left ≫ pullback.snd W.hom f = _
    have ha : ((etaleBaseChange f).map a).left ≫ pullback.snd W.hom f = pullback.snd V.hom f := MorphismProperty.Over.w _
    rw [ha, liftSheet, pullback.lift_snd, Category.assoc]

theorem liftedMap_natural (j : c.Label) : c.liftedMap f a j ≫ (etaleBaseChange f).map a = c.restriction f a j ≫ c.chartMap f j :=
  MorphismProperty.Over.Hom.ext (c.liftSheet_natural f a j)

/-- After any further étale restriction the lifted sheets are still a
coproduct decomposition, using universality of finite coproducts in schemes. -/
def lifted_isColimit : IsColimit (Cofan.mk ((etaleBaseChange f).obj V).left (fun j : c.Label => (c.liftedMap f a j).left)) := by
  let d := Cofan.mk (pullback W.hom f) (c.inclusion f)
  have he : Sigma.desc (c.inclusion f) = c.iso.hom := by
    apply Sigma.hom_ext
    intro j
    exact Sigma.ι_desc _ _
  letI : IsIso (Sigma.desc d.inj) := he ▸ inferInstanceAs (IsIso c.iso.hom)
  let hd := Cofan.isColimitOfIsIsoSigmaDesc d
  let universal := (FinitaryExtensive.isVanKampen_finiteCoproducts hd).isUniversal
  let h := universal.nonempty_isColimit_of_isPullback_left (fun _ => 𝟙 W.left) (pullback.fst W.hom f)
    a.left (fun _ => 𝟙 V.left) (fun _ => a.left) (fun _ => IsPullback.of_id_fst) (etaleBaseChange_square f a)
    (Cofan.mk (pullback V.hom f) (c.liftSheet f a)) (Iso.refl _) (c.inclusion_fst f)
    (by intro j; simpa only [Iso.refl_hom, Category.id_comp] using pullback.lift_fst (𝟙 V.left) (a.left ≫ c.evaluate f j) _)
    (by intro j; simpa only [Iso.refl_hom, Category.id_comp] using c.liftSheet_natural f a j)
  exact h.some
end SplitEtaleChart
end
end ConjectureEGeometry.EtaleBrauer
