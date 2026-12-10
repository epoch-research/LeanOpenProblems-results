import Submission.FlexLaw3
import Submission.OrdinaryRosterAPI29
/-! # Bounded flex frames for the ordinary named line process
-/
noncomputable section
namespace FlexOrdinary3
open Erdos101.Ordinary29 FlexChoice3 FlexVolume3 FlexBasis3 FlexLaw3 Set MeasureTheory Filter Function
variable {X Γ : Type*} [MeasurableSpace X] {I J : Type*}
def Aff (m w : Fin 4 → ℝ) := ∃ a b : ℝ, ∀ j, w j = a + b*m j
def defect (m w : Fin 4 → ℝ) (j : Fin 4) :=
  (w j - w 0) * (m 1 - m 0) - (w 1 - w 0) * (m j - m 0)
lemma aff_iff {m w : Fin 4 → ℝ} (hm : m 0 ≠ m 1) : Aff m w ↔ ∀ j, defect m w j = 0 := by
  constructor
  · rintro ⟨a,b,r⟩ j; simp only [defect,r]; ring
  · intro hr
    let b := (w 1 - w 0)/(m 1 - m 0)
    refine ⟨w 0 - b*m 0,b,fun j => ?_⟩
    dsimp [b]
    field_simp [sub_ne_zero.mpr hm.symm]
    dsimp [defect] at hr
    linear_combination hr j
def activeSpace (D : Layout X) (x : X) : Submodule ℝ ((D.line x) → ℝ) where
  carrier := {w | ∀ e : D.event x, Aff (fun j => D.m x (D.edge x e j)) (fun j => w ((D.sample x).edge e j))}
  zero_mem' := fun _ => ⟨0,0,by simp⟩
  add_mem' {f g} hf hg := by
    intro e
    obtain ⟨a,b,h⟩ := hf e
    obtain ⟨c,d,r⟩ := hg e
    exact ⟨a+c,b+d,fun j => by simp [Pi.add_apply,h,r]; ring⟩
  smul_mem' c f hf := by
    intro e
    obtain ⟨a,b,h⟩ := hf e
    exact ⟨c*a,c*b,fun j => by simp [Pi.smul_apply,h]; ring⟩
def totalSpace (D : Layout X) (x : X) : Submodule ℝ (ℕ → ℝ) where
  carrier := {w | (∀ i ∉ D.line x, w i = 0) ∧ (fun i : D.line x => w i) ∈ activeSpace D x}
  zero_mem' := ⟨by simp,(activeSpace D x).zero_mem⟩
  add_mem' {f g} hf hg := ⟨fun i hi => by simp [hf.1 i hi,hg.1 i hi],(activeSpace D x).add_mem hf.2 hg.2⟩
  smul_mem' c f hf := ⟨fun i hi => by simp [hf.1 i hi],(activeSpace D x).smul_mem c hf.2⟩
lemma mem_totalSpace (D : Layout X) (x : X) (w : ℕ → ℝ) : w ∈ totalSpace D x ↔
    (∀ i ∉ D.line x, w i = 0) ∧ ∀ e ∈ D.event x, Aff (D.m x ∘ D.edge x e) (w ∘ D.edge x e) := by
  constructor
  · intro h; exact ⟨h.1,fun e he => h.2 ⟨e,he⟩⟩
  · intro h; exact ⟨h.1,fun e => h.2 e e.2⟩
lemma rank_finite_of_active (D : Layout X) (x : X) (hd : FiniteDimensional ℝ (activeSpace D x)) :
    ∃ k, RankLE (cubeBall (totalSpace D x)) k := by
  let L : totalSpace D x →ₗ[ℝ] activeSpace D x :=
    { toFun := fun w => ⟨fun i => w.1 i,w.property.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Injective L := by
    intro a b h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ D.line x
    · exact congrArg (fun t : activeSpace D x => t.val ⟨i,hi⟩) h
    · rw [a.property.1 i hi,b.property.1 i hi]
  let := hd
  let := FiniteDimensional.of_injective L hinj
  exact ⟨_, rankLE_of_finrank_le (fun _ h => h.1) (le_refl (Module.finrank ℝ (totalSpace D x)))⟩
variable [AddGroup Γ] [MeasurableSpace Γ] [StandardBorelSpace X] [AddAction Γ X]
  {v : Γ →+ Plane} {μ : Measure X} [IsProbabilityMeasure μ] (O : OrdinaryModel v μ)
lemma slope_ne (x : X) (e : ℕ) (he : e ∈ O.layout.event x) :
    O.layout.m x (O.layout.edge x e 0) ≠ O.layout.m x (O.layout.edge x e 1) := by
  have h := O.gap x _ (O.layout.live x e he 0) _ (O.layout.live x e he 1) (by simp [O.types _ _ he])
  linarith [O.gap_pos]
private abbrev Row := ℕ ⊕ (ℕ × Fin 4)
private def rows (D : Layout X) (q : Row) (x : X) (w : Vec) : ℝ := by
  classical
  exact match q with
    | .inl i => if i ∈ D.line x then 0 else readVec w i
    | .inr (e,j) => if e ∈ D.event x then defect (D.m x ∘ D.edge x e) (readVec w ∘ D.edge x e) j else 0
omit [AddGroup Γ] [MeasurableSpace Γ] [StandardBorelSpace X] [AddAction Γ X] [IsProbabilityMeasure μ] in
private lemma rows_meas (D : Layout X) (q : Row) (w : Vec) : Measurable (fun x => rows D q x w) := by
  classical
  rcases q with i | ⟨e,j⟩
  · exact Measurable.ite (D.hline i) measurable_const measurable_const
  · apply Measurable.ite (D.hevent e) _ measurable_const
    have hm k : Measurable (fun x => D.m x (D.edge x e k)) := Problem.measurable_eval_at D.hm (D.hedge e k)
    have hw k : Measurable (fun x => readVec w (D.edge x e k)) := (measurable_of_countable (readVec w)).comp (D.hedge e k)
    exact (((hw j).sub (hw 0)).mul ((hm 1).sub (hm 0))).sub (((hw 1).sub (hw 0)).mul ((hm j).sub (hm 0)))
omit [AddGroup Γ] [MeasurableSpace Γ] [StandardBorelSpace X] [AddAction Γ X] [IsProbabilityMeasure μ] in
private lemma rows_cont (D : Layout X) (q : Row) (x : X) : Continuous (rows D q x) := by
  classical
  change Continuous (fun w => rows D q x w)
  rcases q with i | ⟨e,j⟩
  · by_cases h : i ∈ D.line x <;> simp [rows,h,readVec]
    all_goals fun_prop
  · by_cases h : e ∈ D.event x <;> simp [rows,h,defect,readVec] <;> fun_prop
def ordinary : Problem X := by
  let f : ℕ → Row := (exists_surjective_nat Row).choose
  have hf : Surjective f := (exists_surjective_nat Row).choose_spec
  refine ⟨totalSpace O.layout, fun n => rows O.layout (f n),fun _ _ => rows_meas ..,
    fun _ _ => rows_cont ..,?_⟩
  intro x w
  rw [mem_totalSpace]
  have hq : (∀ n, rows O.layout (f n) x w = 0) ↔ ∀ q, rows O.layout q x w = 0 := (hf.forall (p := fun q => rows O.layout q x w = 0)).symm
  rw [hq]
  classical
  constructor
  · intro hw q
    rcases q with i | ⟨e,j⟩
    · by_cases h : i ∈ O.layout.line x <;> simp [rows,h,hw.1]
    · by_cases h : e ∈ O.layout.event x <;> simp [rows,h]
      exact (aff_iff (slope_ne O x e h)).1 (hw.2 e h) j
  · intro h
    refine ⟨fun i hi => ?_,fun e he => (aff_iff (slope_ne O x e he)).2 fun j => ?_⟩
    · simpa [rows,hi] using h (.inl i)
    · simpa [rows,he] using h (.inr (e,j))
abbrev back (g : Γ) (x : X) : ℕ ≃ ℕ := (O.lineMove.perm g x).symm
lemma back_measurable (i : ℕ) : Measurable (fun z : Γ × X => back O z.1 z.2 i) := by
  apply measurable_to_countable'
  intro j
  have h : {z : Γ × X | (O.lineMove.perm z.1 z.2).symm i = j} =
      {z | i = O.lineMove.perm z.1 z.2 j} := by ext; exact Equiv.symm_apply_eq _
  change MeasurableSet {z : Γ × X | (O.lineMove.perm z.1 z.2).symm i = j}
  rw [h]; exact measurableSet_eq_fun measurable_const (O.lineMove.joint j)
theorem total_cov (g : Γ) (x : X) (w : ℕ → ℝ) :
    w ∘ back O g x ∈ totalSpace O.layout (g +ᵥ x) ↔ w ∈ totalSpace O.layout x := by
  let D := O.layout
  let E := O.eventMove.perm g x
  let L := O.lineMove.perm g x
  rw [mem_totalSpace,mem_totalSpace]
  have hs (e : ℕ) (he : e ∈ D.event x) :
      O.layout.m (g +ᵥ x) ∘ O.layout.edge (g +ᵥ x) (E e) = O.layout.m x ∘ O.layout.edge x e := by
    funext j
    simp only [comp_apply, E, O.edge_cov g x e he j]
    exact O.m_cov _ _ _ (O.layout.live _ _ he j)
  have hw (e : ℕ) (he : e ∈ D.event x) :
      (w ∘ back O g x) ∘ O.layout.edge (g +ᵥ x) (E e) = w ∘ O.layout.edge x e := by
    funext j
    simp [E,back, O.edge_cov g x e he j]
  constructor
  · intro h
    refine ⟨fun i hi => ?_,fun e he => ?_⟩
    · have hh := h.1 (L i) (by simpa only [L,O.lineMove.live] using hi)
      simpa only [comp_apply,L,back,Equiv.symm_apply_apply] using hh
    · simpa only [hs e he,hw e he] using h.2 (E e) ((O.eventMove.live g x e).2 he)
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := L.surjective i
      simpa only [comp_apply,L,O.lineMove.live,back,Equiv.symm_apply_apply] using h.1 j
    · intro e
      obtain ⟨a,rfl⟩ := E.surjective e
      intro hn
      have h₀ := (O.eventMove.live g x a).1 hn
      simpa only [hs a h₀, hw a h₀] using h.2 a h₀
theorem bounded_frame [ErgodicVAdd Γ X μ]
    (hfinite : ∀ᵐ x ∂μ, FiniteDimensional ℝ (activeSpace O.layout x)) :
    ∃ k : ℕ, ∃ (ν : Measure (X × LabelFrame k)) (p : X → Pivot k),
      IsProbabilityMeasure ν ∧ MeasurePreserving Prod.fst ν μ ∧ Measurable p ∧
      (∀ᵐ z ∂ν, Fits (cubeBall (totalSpace O.layout z.1)) (p z.1) z.2) ∧
      ∀ g : Γ, MeasurePreserving (fun z : X × LabelFrame k => (g +ᵥ z.1,reindex (back O g) z)) ν ν := by
  let P := ordinary O
  obtain ⟨k,hr⟩ := P.exists_ae_rankSet (G := Γ) μ (hfinite.mono (rank_finite_of_active O.layout))
    (fun g => ae_of_all _ fun x => ⟨back O g x,total_cov O g x⟩)
  obtain ⟨ν,p,hfst,hp,hfit,hpres⟩ := exists_frame_law P k μ hr
  exact ⟨k,ν,p,⟨by simpa using hfst.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet⟩,
    hfst,hp,hfit,fun g => hpres _ (back O g) (O.preserving g)
      (fun i => (back_measurable O i).comp measurable_prodMk_left) (ae_of_all _ (total_cov O g))⟩
@[instance_reducible] def frameAct (k : ℕ) : AddAction Γ (X × LabelFrame k) where
  vadd g z := (g +ᵥ z.1, reindex (back O g) z)
  zero_vadd z := by
    apply Prod.ext (zero_vadd Γ _)
    funext j i
    exact congrArg (z.2 j) ((Equiv.symm_apply_eq _).mpr (O.lineMove.zero z.1 i).symm)
  add_vadd g h z := by
    apply Prod.ext (add_vadd g h z.1)
    funext j i
    apply congrArg (z.2 j)
    apply (Equiv.symm_apply_eq _).mpr
    change i = O.lineMove.perm (g+h) z.1 ((back O h z.1) ((back O g (h +ᵥ z.1)) i))
    rw [O.lineMove.add]
    simp [back]
lemma frameAct_joint (k : ℕ) :
    Measurable (fun u : Γ × (X × LabelFrame k) => (u.1 +ᵥ u.2.1,reindex (back O u.1) u.2)) := by
  let s := fun u : Γ × (X × LabelFrame k) => (u.1,u.2.1)
  have hs : Measurable s := measurable_fst.prodMk measurable_snd.fst
  refine (O.joint.comp hs).prodMk (measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun i => ?_)))
  exact Problem.measurable_eval_at (f := fun z : Γ × (X × LabelFrame k) => z.2.2 j)
    (fun l => (measurable_snd.snd.eval (a := j)).eval (a := l)) ((back_measurable O i).comp hs)
end FlexOrdinary3
