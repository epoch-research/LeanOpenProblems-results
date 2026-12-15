import Submission.Trial
import Submission.Reference

/-! Simultaneous control on a finite interval by ruling out the first failure. -/
namespace Erdos66
open Filter Finset

/-- The diagonal term alone counts all representations inside a single block.
When nonzero it is covered by the block estimate. -/
private lemma self_count_le {A : ℕ → Finset ℤ} {b₀ a : ℕ} {q : Params}
    (hA : Fits A) (ha : b₀ ≤ a) (hok : BlockOK A b₀ a (12*q.ε)) (n : ℤ) :
    ((cells n (A a) (A a)).card : ℝ) ≤ 112 * a := by
  rcases (cells n (A a) (A a)).eq_empty_or_nonempty with hc | ⟨x, hx⟩
  · rw [hc, card_empty, Nat.cast_zero]
    positivity
  have hn : n ∈ targets a := by
    obtain ⟨hx, hy⟩ := mem_cells.mp hx
    have hx' := mem_block.mp (hA a hx)
    have hy' := mem_block.mp (hA a hy)
    rw [Int.cast_sub] at hy'
    rw [mem_targets]
    constructor <;> linarith only [hx', hy', Real.exp_pos (a : ℝ)]
  have hsub : Icc b₀ a ⊆ range (a+1) := fun _ hi ↦
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  have hsum : ∑ i ∈ Icc b₀ a, ideal i a n ≤ 100 :=
    (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ ideal_nonneg i a n).trans (ideals_le a n)
  calc
    _ = actual A a a n := by simp [actual, ords]
    _ ≤ ∑ i ∈ Icc b₀ a, actual A i a n :=
      single_le_sum (f := fun i ↦ actual A i a n)
        (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mem_Icc.mpr ⟨ha, le_rfl⟩)
    _ ≤ _ := by
      have ha' := Nat.cast_nonneg (α := ℝ) a
      linarith only [(abs_le.mp (hok n hn)).2, mul_le_mul_of_nonneg_left hsum ha',
        mul_le_mul_of_nonneg_right q.he' ha']

/-- Successful earlier blocks supply the `Past` hypothesis at the next block. -/
private lemma blocks_of_no_failure {A : ℕ → Finset ℤ} {b₀ M : ℕ} {f : ℕ → Params}
    (hA : Fits A) (h : ∀ b ∈ Icc b₀ M, ¬(Past A b₀ b ∧ ¬BlockOK A b₀ b (12*(f b).ε))) :
    ∀ b ∈ Icc b₀ M, BlockOK A b₀ b (12*(f b).ε) := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb
    by_contra hbad
    apply h b hb
    refine ⟨?_, hbad⟩
    intro a ha n
    obtain ⟨ha₀, hab⟩ := mem_Ico.mp ha
    have hok := ih a hab (mem_Icc.mpr ⟨ha₀, hab.le.trans (mem_Icc.mp hb).2⟩)
    refine (self_count_le (q := f a) hA ha₀ hok n).trans ?_
    have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab.le
    linarith only [hab', Nat.cast_nonneg (α := ℝ) b]

/-- One finite choice of the three laws serves every block up to `M` and
all the neighborhoods requested by the parameters. -/
private lemma finite_trial (B : Book) (M : ℕ) :
    ∃ (μ ν : Law Table) (π : Law (Key → Bool)), ∀ b ≤ M,
      μ.Indep (B.nodes b) B.shifts ∧ ν.Indep (B.urns b) B.colors ∧
      ∀ q, π.Indep (B.verts q b) (Law.bern B.prob) := by
  classical
  obtain ⟨μ, hμ⟩ := Law.independent ((range (M+1)).biUnion B.nodes) B.shifts
  obtain ⟨ν, hν⟩ := Law.independent ((range (M+1)).biUnion B.urns) B.colors
  obtain ⟨π, hπ⟩ := Law.independent ((range (M+1)).biUnion B.vertices) (Law.bern B.prob)
  refine ⟨μ, ν, π, ?_⟩
  intro b hb
  have hb' := mem_range.mpr (Nat.lt_succ_of_le hb)
  refine ⟨hμ.mono (subset_biUnion_of_mem _ hb'), hν.mono (subset_biUnion_of_mem _ hb'), ?_⟩
  intro q
  have hsub : Book.neighborhood q b ⊆ range (M+1) :=
    (filter_subset ..).trans (range_mono (Nat.succ_le_succ hb))
  exact hπ.mono (biUnion_subset_biUnion_of_subset_left _ hsub)

private lemma cube_tail_lt_one {b₀ M : ℕ} (h₀ : 20 ≤ b₀) :
    (∑ b ∈ Icc b₀ M, 10/(b:ℝ)^3) < 1 := by
  rcases le_or_gt b₀ M with h | h
  · let F (b : ℕ) := -(10/(b:ℝ))
    have h₀' : (20:ℝ) ≤ b₀ := by exact_mod_cast h₀
    calc
      _ ≤ ∑ b ∈ Icc b₀ M, (F (b+1) - F b) := by
        refine sum_le_sum fun b hb ↦ ?_
        have hb' := h₀'.trans (Nat.cast_le.mpr (mem_Icc.mp hb).1)
        have hbpos : 0 < (b:ℝ) := by linarith
        simp only [F, Nat.cast_add_one, neg_sub_neg]
        field_simp
        linarith only [hb', sq_nonneg ((b:ℝ)-2)]
      _ = F (M+1) - F b₀ := sum_Icc_sub h F
      _ ≤ 10/(b₀:ℝ) := by
        simp only [F, neg_sub_neg]
        exact sub_le_self _ (by positivity)
      _ < 1 := (div_lt_one (by linarith : (0:ℝ) < b₀)).mpr (by linarith)
  · simp [Icc_eq_empty_of_lt h]

/-- A finite union of these exceptional events cannot cover the sample space. -/
private lemma avoid_failures {Ω : Type} (μ : Law Ω) {b₀ M : ℕ} (h₀ : 20 ≤ b₀)
    (fail : ℕ → Ω → Prop) (h : ∀ b ∈ Icc b₀ M, μ.prob (fail b) ≤ 10/(b:ℝ)^3) :
    ∃ x, ∀ b ∈ Icc b₀ M, ¬fail b x := by
  have hlt : μ.prob (fun x ↦ ∃ b ∈ Icc b₀ M, fail b x) < 1 :=
    (μ.prob_union_le (Icc b₀ M) fail).trans_lt ((sum_le_sum h).trans_lt (cube_tail_lt_one h₀))
  by_contra! hbad
  simp only [Law.prob, hbad, if_true, Law.avg_const, lt_self_iff_false] at hlt

/-- Schedule the fixed-parameter thresholds, then choose a single trial avoiding
all possible first failures on the requested finite interval. -/
theorem simultaneous (hs : Schedule) (h : Book.OneBlock) : FiniteBlocks := by
  choose T hT using fun q : Params ↦ eventually_atTop.mp (h q)
  obtain ⟨B, f, hε, hB⟩ := hs T
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (20 : ℕ)).and hB)
  refine ⟨b₀, fun b ↦ 12*(f b).ε, ?_, ?_⟩
  · simpa using hε.const_mul (12 : ℝ)
  intro M
  obtain ⟨μ, ν, π, hind⟩ := finite_trial B M
  let fail (b : ℕ) (x : Trial) :=
    Past (B.sample x) b₀ b ∧ ¬BlockOK (B.sample x) b₀ b (12*(f b).ε)
  have hp (b : ℕ) (hb : b ∈ Icc b₀ M) :
      (trialLaw μ ν π).prob (fail b) ≤ 10/(b:ℝ)^3 := by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hb
    obtain ⟨-, ht, hv, hi⟩ := hb₀ b hlo
    obtain ⟨hμ, hν, hπ⟩ := hind b hhi
    exact hT (f b) b ht B hv hi b₀ μ ν π hμ hν (hπ (f b))
  obtain ⟨x, hx⟩ := avoid_failures (trialLaw μ ν π) (hb₀ b₀ le_rfl).1 fail hp
  have hA : Fits (B.sample x) := B.fits x.1 x.2.1 x.2.2
  exact ⟨B.sample x, hA, blocks_of_no_failure (f := f) hA hx⟩

end Erdos66
