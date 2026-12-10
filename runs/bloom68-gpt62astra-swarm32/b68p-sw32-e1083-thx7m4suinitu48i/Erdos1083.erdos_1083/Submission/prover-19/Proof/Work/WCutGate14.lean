import Submission.Proof.Work.WitnessCut14
import Submission.Proof.Work.RealRank

/-!
# Restricting a witness cut to an active coordinate projection

Select `J` once, on the parent support `S`. Use `Gate.π J ∘ w` as the point map
in `cut_at`. The product of the resulting cut factors gives *one* added ambient
real equation, with no increase in total degree. Its zero child has strictly
fewer active projections. An edge on the wall keeps its own ambient witness;
there is no injectivity assumption on the witness map.
-/

namespace Erdos1083.WitnessCut14

open Finset MvPolynomial HamCut.Partition

noncomputable section

variable {σ ι α β : Type*}

namespace Gate

/-- Attainment of the projection dimension. Positivity rules out an empty active list. -/
theorem exists_max_active [Fintype σ] {S : Set (σ → ℝ)}
    (hd : 0 < (RealRank.active S).sup Finset.card) :
    ∃ J ∈ RealRank.active S, J.card = (RealRank.active S).sup Finset.card := by
  have hne : (RealRank.active S).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ by
    simp [he] at hd
  obtain ⟨J, hJ, he⟩ := (RealRank.active S).exists_mem_eq_sup hne Finset.card
  exact ⟨J, hJ, he.symm⟩

/-- The numbered slots are exactly the coordinates of `J`, each used once. -/
def slots (J : Finset σ) : Fin J.card ↪ σ :=
  J.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

@[simp] theorem range_slots (J : Finset σ) : Set.range (slots J) = (J : Set σ) := by
  ext i
  constructor
  · rintro ⟨k, rfl⟩
    exact (J.equivFin.symm k).property
  · intro hi
    exact ⟨J.equivFin ⟨i, hi⟩, congrArg Subtype.val (J.equivFin.symm_apply_apply _)⟩

/-- Restriction of an actual ambient witness, in the `Point J.card` format of a cut. -/
def π (J : Finset σ) (v : σ → ℝ) : Point J.card := v ∘ slots J

@[simp] theorem π_apply (J : Finset σ) (v : σ → ℝ) (i : Fin J.card) :
    π J v i = v (slots J i) := rfl

/-- Numbering the slots does not change the open-projection test. -/
theorem mem_active_iff [Fintype σ] {S : Set (σ → ℝ)} {J : Finset σ} :
    J ∈ RealRank.active S ↔ (interior (π J '' S)).Nonempty := by
  let e := (Homeomorph.piCongrLeft (Y := fun _ : J ↦ ℝ) J.equivFin.symm).symm
  rw [RealRank.mem_active, RealRank.OpenProjection, ← Set.image_nonempty (f := ⇑e),
    e.image_interior, RealRank.project, Set.image_image]
  rfl

/-- The ambient equation used to cut the parent. -/
def ambient (J : Finset σ) (q : Poly J.card) : MvPolynomial σ ℝ := rename (slots J) q

@[simp] theorem eval_ambient (J : Finset σ) (q : Poly J.card) (v : σ → ℝ) :
    eval v (ambient J q) = eval (π J v) q := eval_rename _ _ _

@[simp] theorem ambient_ne_zero {J : Finset σ} {q : Poly J.card} :
    ambient J q ≠ 0 ↔ q ≠ 0 := (rename_eq_zero_iff_of_injective q (slots J).injective).not

theorem ambient_degree_le (J : Finset σ) (q : Poly J.card) :
    (ambient J q).totalDegree ≤ q.totalDegree := totalDegree_rename_le _ _

/-- The child is a locus in the *original* ambient witness space. -/
def child (S : Set (σ → ℝ)) (J : Finset σ) (q : Poly J.card) : Set (σ → ℝ) :=
  {v ∈ S | eval (π J v) q = 0}

@[simp] theorem mem_child {S : Set (σ → ℝ)} {J : Finset σ} {q : Poly J.card} {v : σ → ℝ} :
    v ∈ child S J q ↔ v ∈ S ∧ eval (π J v) q = 0 := Iff.rfl

theorem child_subset (S : Set (σ → ℝ)) (J : Finset σ) (q : Poly J.card) :
    child S J q ⊆ S := fun _ hv ↦ hv.1

theorem child_eq_ambient (S : Set (σ → ℝ)) (J : Finset σ) (q : Poly J.card) :
    child S J q = S ∩ {v | eval v (ambient J q) = 0} := by
  ext v
  simp only [mem_child, Set.mem_inter_iff, Set.mem_ofPred_eq, eval_ambient]

/-- Strict progress in the active-list potential, even if another projection of the
same cardinality survives on the child. No density or irreducibility of `S` is needed. -/
theorem progress [Fintype σ] {S : Set (σ → ℝ)} {J : Finset σ} (hJ : J ∈ RealRank.active S)
    {q : Poly J.card} (hq : q ≠ 0) :
    (RealRank.active (child S J q)).card < (RealRank.active S).card := by
  apply RealRank.gate_progress (child_subset S J q) hJ
    (p := rename J.equivFin.symm q) ((rename_eq_zero_iff_of_injective q J.equivFin.symm.injective).not.mpr hq)
  intro v hv
  rw [eval_rename]
  exact hv.2

/-- Later restrictions inside the wall need not be the whole zero locus. -/
theorem progress_of_subset [Fintype σ] {S V : Set (σ → ℝ)} {J : Finset σ}
    (hJ : J ∈ RealRank.active S) {q : Poly J.card} (hq : q ≠ 0) (hV : V ⊆ child S J q) :
    (RealRank.active V).card < (RealRank.active S).card :=
  (card_le_card (RealRank.active_mono hV)).trans_lt (progress hJ hq)

/-- A real sign dictionary extends by the single renamed test. Both format bounds
are explicit; no new quantifier elimination is needed for this gate operation. -/
theorem child_dictionary {S : Set (σ → ℝ)} {T : Finset (MvPolynomial σ ℝ)}
    (hT : RealRank.Dict S T) {D : ℕ} (hD : ∀ p ∈ T, p.totalDegree ≤ D)
    (J : Finset σ) (q : Poly J.card) :
    ∃ U : Finset (MvPolynomial σ ℝ), RealRank.Dict (child S J q) U ∧ U.card ≤ T.card + 1 ∧
      ∀ p ∈ U, p.totalDegree ≤ max D q.totalDegree := by
  classical
  refine ⟨insert (ambient J q) T, ?_, card_insert_le .., ?_⟩
  · rw [child_eq_ambient]
    intro v hv u hmatch
    refine ⟨hT v hv.1 u (fun p hp ↦ hmatch p (mem_insert_of_mem hp)), ?_⟩
    have he := hmatch (ambient J q) (mem_insert_self ..)
    change SignType.sign (eval v (ambient J q)) = SignType.sign (eval u (ambient J q)) at he
    rw [show eval v (ambient J q) = 0 from hv.2, sign_zero] at he
    exact sign_eq_zero_iff.mp he.symm
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact (ambient_degree_le J q).trans (le_max_right ..)
    · exact (hD _ hp).trans (le_max_left ..)

/-- Exact routing for a chosen witness `w e`: not just some point in the projection. -/
theorem mem_wall_iff {E : Finset ι} {S : Set (σ → ℝ)} {w : ι → σ → ℝ}
    (hw : ∀ e ∈ E, w e ∈ S) (J : Finset σ) {t : ℕ} (F : Fin t → Poly J.card) (e : ι) :
    e ∈ wall E (π J ∘ w) F ↔ e ∈ E ∧ w e ∈ child S J (∏ i, F i) := by
  classical
  exact ⟨fun he ↦ ⟨(mem_filter.mp he).1, hw e (mem_filter.mp he).1, (mem_filter.mp he).2⟩,
    fun ⟨he, hv⟩ ↦ mem_filter.mpr ⟨he, hv.2⟩⟩

/-- The lift also works when projected positions are supplied separately, and witnesses
have only been chosen on selected labels. Any original incidence predicate `R` is kept. -/
theorem wall_lifts {E : Finset ι} {S : Set (σ → ℝ)} {J : Finset σ} {p : ι → Point J.card}
    {R : ι → (σ → ℝ) → Prop} {t : ℕ} (F : Fin t → Poly J.card)
    (h : ∀ e ∈ E, ∃ v ∈ S, R e v ∧ π J v = p e) :
    ∀ e ∈ wall E p F, ∃ v ∈ child S J (∏ i, F i), R e v ∧ π J v = p e := by
  classical
  intro e he
  obtain ⟨v, hv, hR, hπ⟩ := h e (mem_filter.mp he).1
  exact ⟨v, ⟨hv, hπ.symm ▸ (mem_filter.mp he).2⟩, hR, hπ⟩

end Gate

/-- A cut's actual wall is one controlled ambient equation; its support strictly
progresses, and the labels on it are exactly the original labels whose witness lies there. -/
theorem Cut.wall_gate [Fintype σ] {J : Finset σ} {S : Set (σ → ℝ)} {E : Finset ι}
    {w : ι → σ → ℝ} {x : ι → α} {y : ι → β} {a b H k r : ℕ}
    (c : Cut E (Gate.π J ∘ w) x y a b H k r) (hJ : J ∈ RealRank.active S)
    (hw : ∀ e ∈ E, w e ∈ S) :
    let P := Gate.ambient J (∏ i, c.F i)
    let V := S ∩ {v | eval v P = 0}
    P ≠ 0 ∧ P.totalDegree ≤ 2 * J.card^2 * 2^(H*k) ∧
      (RealRank.active V).card < (RealRank.active S).card ∧
      ∀ e, e ∈ wall E (Gate.π J ∘ w) c.F ↔ e ∈ E ∧ w e ∈ V := by
  dsimp only
  rw [← Gate.child_eq_ambient]
  exact ⟨Gate.ambient_ne_zero.mpr c.poly_ne_zero, (Gate.ambient_degree_le ..).trans c.degree_le,
    Gate.progress hJ c.poly_ne_zero, Gate.mem_wall_iff hw J c.F⟩

end
end Erdos1083.WitnessCut14
