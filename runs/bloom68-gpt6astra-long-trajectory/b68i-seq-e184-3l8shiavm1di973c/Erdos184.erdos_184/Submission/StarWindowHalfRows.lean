import Submission.StarWindowReservoirStages

/-!
# Direct half-label tests on actual current rows

The direct tests retain a quarter of EACH current row, rather than a quarter
of an old protected partition or an old stationary mean. The complementary
sets have the same law, but are never asserted to be independent.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowHalf
open FiniteLaw StarWindowFiniteKernel StarWindowBernoulli StarWindowPuncture
  StarWindow StarWindowReservoir
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

/-- Simultaneous relative tests on a fixed family of actual current rows. -/
def RowsGood (rows : I → Finset V) (x : V → Bool) : Prop :=
  ∀ i, ((rows i).card : ℝ) / 4 ≤ count (rows i) x

lemma half_row_tail (r : Finset V) :
    (half V).prob (fun x => count r x < (r.card : ℝ) / 4) ≤ Real.exp (-(r.card : ℝ) / 16) := by
  have ht := selected_lower_tail (fun _ : V => (1 / 2 : ℝ))
    (fun _ => by norm_num) (fun _ => by norm_num) r
  have he : (∑ _i ∈ r, (1 / 2 : ℝ)) = (r.card : ℝ) / 2 := by simp [div_eq_mul_inv]
  rw [he] at ht
  convert ht using 1
  · congr 1
    funext x
    congr 1
    ring
  · congr 1
    ring

/-- Overlapping rows are union-bounded under the ONE original half product sample. -/
theorem half_rows_failure (rows : I → Finset V) {g : ℝ}
    (hrows : ∀ i, g ≤ ((rows i).card : ℝ)) :
    (half V).prob (fun x => ¬RowsGood rows x) ≤
      (Fintype.card I : ℝ) * Real.exp (-g / 16) := by
  calc
    _ = (half V).prob (fun x => ∃ i ∈ (Finset.univ : Finset I),
        count (rows i) x < ((rows i).card : ℝ) / 4) := by
      congr 1
      funext x
      simp only [RowsGood, not_forall, not_le, Finset.mem_univ, true_and]
    _ ≤ ∑ i, (half V).prob (fun x => count (rows i) x < ((rows i).card : ℝ) / 4) :=
      prob_union_le _ Finset.univ _
    _ ≤ ∑ _i : I, Real.exp (-g / 16) := by
      apply Finset.sum_le_sum
      intro i _
      exact (half_row_tail (rows i)).trans (Real.exp_le_exp.mpr (by linarith [hrows i]))
    _ = _ := by simp

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One physical half with its current-row tests. -/
def OneHalfGood (g : ℝ) (rows : I → Finset V) (x : V → Bool) : Prop :=
  BulkGood G (g / (2 ^ 14 : ℝ)) (selected x) ∧ RowsGood rows x

/-- The TWO COMPLEMENTARY halves of a single assignment. -/
def TwoHalfGood (g : ℝ) (rows : I → Finset V) (x : V → Bool) : Prop :=
  OneHalfGood G g rows x ∧ OneHalfGood G g rows (complement x)

theorem one_half_failure [Nonempty V] {N g : ℝ} (hn : Gates N g)
    (horder : (Fintype.card V : ℝ) ≤ N)
    (hdegree : ∀ v, g ≤ (G.degree v : ℝ)) (hgap : HasGap G g)
    (rows : I → Finset V) (hrows : ∀ i, g ≤ ((rows i).card : ℝ)) :
    (half V).prob (fun x => ¬OneHalfGood G g rows x) ≤
      256 * stageBudget N g + (Fintype.card I : ℝ) * Real.exp (-g / 16) := by
  have he : (fun x => ¬OneHalfGood G g rows x) = (fun x =>
      ¬BulkGood G (g / (2 ^ 14 : ℝ)) (selected x) ∨ ¬RowsGood rows x) := by
    funext x
    simp only [OneHalfGood, not_and_or]
  rw [he]
  exact (prob_or_le _ _ _).trans (add_le_add
    (half_bulk_failure G hn horder hdegree hgap) (half_rows_failure rows hrows))

/-- The audited 512-stage allowance plus BOTH direct-half row tests. -/
theorem two_half_failure [Nonempty V] {N g : ℝ} (hn : Gates N g)
    (horder : (Fintype.card V : ℝ) ≤ N)
    (hdegree : ∀ v, g ≤ (G.degree v : ℝ)) (hgap : HasGap G g)
    (rows : I → Finset V) (hrows : ∀ i, g ≤ ((rows i).card : ℝ))
    (hcount : (Fintype.card I : ℝ) ≤ 2 * N) :
    (half V).prob (fun x => ¬TwoHalfGood G g rows x) ≤
      512 * stageBudget N g + 4 * N * Real.exp (-g / 16) := by
  have ht := one_half_failure G hn horder hdegree hgap rows hrows
  have hc : (half V).prob (fun x => ¬OneHalfGood G g rows (complement x)) ≤
      256 * stageBudget N g + (Fintype.card I : ℝ) * Real.exp (-g / 16) := by
    rw [half_prob_complement (fun x => ¬OneHalfGood G g rows x)]
    exact ht
  have he : (fun x => ¬TwoHalfGood G g rows x) = (fun x =>
      ¬OneHalfGood G g rows x ∨ ¬OneHalfGood G g rows (complement x)) := by
    funext x
    simp only [TwoHalfGood, not_and_or]
  rw [he]
  have hu := (prob_or_le (half V) (fun x => ¬OneHalfGood G g rows x)
    (fun x => ¬OneHalfGood G g rows (complement x))).trans (add_le_add ht hc)
  have hm := mul_le_mul_of_nonneg_right hcount (Real.exp_pos (-g / 16)).le
  linarith

/-- Strict success under only graph hypotheses and the two audited numeric gates. -/
theorem two_half_failure_lt_quarter [Nonempty V] {N g : ℝ} (hn : Gates N g)
    (horder : (Fintype.card V : ℝ) ≤ N)
    (hdegree : ∀ v, g ≤ (G.degree v : ℝ)) (hgap : HasGap G g)
    (rows : I → Finset V) (hrows : ∀ i, g ≤ ((rows i).card : ℝ))
    (hcount : (Fintype.card I : ℝ) ≤ 2 * N) :
    (half V).prob (fun x => ¬TwoHalfGood G g rows x) < 1 / 4 := by
  have ht := two_half_failure G hn horder hdegree hgap rows hrows hcount
  have hm := hn.all_stage_budget
  have hs := hn.half_rows_budget
  linarith

/-- A genuine positive-mass partition exists; no success event was used to define its law. -/
theorem exists_two_half_good [Nonempty V] {N g : ℝ} (hn : Gates N g)
    (horder : (Fintype.card V : ℝ) ≤ N)
    (hdegree : ∀ v, g ≤ (G.degree v : ℝ)) (hgap : HasGap G g)
    (rows : I → Finset V) (hrows : ∀ i, g ≤ ((rows i).card : ℝ))
    (hcount : (Fintype.card I : ℝ) ≤ 2 * N) :
    ∃ x : V → Bool, 0 < (half V).weight x ∧ TwoHalfGood G g rows x := by
  have ht := two_half_failure_lt_quarter G hn horder hdegree hgap rows hrows hcount
  have he := exists_positive_outside (half V) (fun x => ¬TwoHalfGood G g rows x)
    (ht.trans (by norm_num : (1 / 4 : ℝ) < 1))
  simpa only [not_not] using he

end StarWindowHalf
