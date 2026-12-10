import Submission.WebCharts3

/-! A single growing sequence from the counter-web bound. The charts are padded in
rank space only: their hot counts are the actual event counts of the chosen webs. -/

namespace Erdos101.WebSequence3
open StationaryLimit27 RankLaw27 RankFiniteWiring3 JumpClock27
open WebCharts3 (Web)
open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section

/-- Exactly the conclusion of `ShearedWeb12.counter_web`. -/
abbrev CounterWeb : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ B : ℕ, ∃ W : Web, B ≤ W.S.card ∧ W.S.card ^ 2 ≤ C * W.M.card

/-- The choices used by every subsequent chart and by the stationary law. -/
structure Data where
  C : ℕ
  C_pos : 0 < C
  W : ℕ → Web
  grows : ∀ j, j + 1 ≤ (W j).S.card
  dense : ∀ j, (W j).S.card ^ 2 ≤ C * (W j).M.card

/-- Choose at threshold `j+1`, keeping the given reciprocal density at every index. -/
def ofBound (C : ℕ) (hC : 0 < C)
    (h : ∀ B : ℕ, ∃ W : Web, B ≤ W.S.card ∧ W.S.card ^ 2 ≤ C * W.M.card) : Data where
  C := C
  C_pos := hC
  W j := (h (j + 1)).choose
  grows j := (h (j + 1)).choose_spec.1
  dense j := (h (j + 1)).choose_spec.2

def ofCounter (h : CounterWeb) : Data := ofBound h.choose h.choose_spec.1 h.choose_spec.2

namespace Data
variable (s : Data)

def side (j : ℕ) : ℕ := 3 * (s.W j).S.card

def c (j : ℕ) : Chart Unit D K (s.side j) := WebCharts3.chart (s.W j) (s.side j)

def δ : ℝ≥0∞ := 1 / (16 * (s.C : ℝ≥0∞))

lemma δ_pos : 0 < s.δ := ENNReal.div_pos one_ne_zero (by finiteness)

lemma card_le_side (j : ℕ) : (s.W j).S.card ≤ s.side j := by
  unfold side; omega

lemma hs : Tendsto s.side atTop atTop :=
  tendsto_atTop_mono (fun j => (Nat.le_succ j).trans ((s.grows j).trans (s.card_le_side j))) tendsto_id

lemma hr (j : ℕ) (z : Torus (s.side j)) (i : D) (a : Rank) (h : (s.c j).edge z i = some a) :
    (s.c j).hot (z + quotient _ a) = 1 ∧ (s.c j).edge (z + quotient _ a) (flip i) = some (-a) := by
  have hf := WebCharts3.fields (s.W j) (s.card_le_side j) h
  exact ⟨hf.1, hf.2.1⟩

lemma hmiss (i : D) : Tendsto (fun j =>
    (Nat.card {z // (s.c j).hot z = 1 ∧ (s.c j).edge z i = none} : ℝ≥0∞) /
      Fintype.card (Torus (s.side j))) atTop (𝓝 0) := by
  apply sparse_ratio s.side _ s.hs 2
  intro j
  exact ((WebCharts3.bounds (s.W j) (s.card_le_side j)).2.2 i).trans
    (Nat.mul_le_mul_left 2 (Nat.le_succ _))

lemma htot (j : ℕ) (i : D) : ∑ z, value ((s.c j).edge z i) ≤ 4 * Fintype.card (Torus (s.side j)) :=
  (WebCharts3.bounds (s.W j) (s.card_le_side j)).2.1 i

lemma count_hot (j : ℕ) : Nat.card {z // (s.c j).hot z = 1} = (s.W j).M.card :=
  WebCharts3.count_hot (s.W j) (s.card_le_side j)

/-- `Torus n` has period `n+1`. Since each web is nonempty in sites,
`3 * |S| + 1 ≤ 4 * |S|`; this accounts for the factor `16`. -/
lemma board_bound (j : ℕ) : Fintype.card (Torus (s.side j)) ≤ (16 * s.C) * (s.W j).M.card := by
  have hg := s.grows j
  have hside : s.side j + 1 ≤ 4 * (s.W j).S.card := by unfold side; omega
  calc
    Fintype.card (Torus (s.side j)) = (s.side j + 1) * (s.side j + 1) := torusCard _
    _ ≤ (4 * (s.W j).S.card) * (4 * (s.W j).S.card) := Nat.mul_le_mul hside hside
    _ = 16 * (s.W j).S.card ^ 2 := by ring
    _ ≤ 16 * (s.C * (s.W j).M.card) := Nat.mul_le_mul_left 16 (s.dense j)
    _ = _ := (Nat.mul_assoc ..).symm

lemma hot_density (j : ℕ) : s.δ ≤
    (Nat.card {z // (s.c j).hot z = 1} : ℝ≥0∞) / Fintype.card (Torus (s.side j)) := by
  have hn : (Fintype.card (Torus (s.side j)) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hC : (s.C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr s.C_pos.ne'
  rw [s.count_hot j, δ, one_div, ENNReal.le_div_iff_mul_le (.inl hn) (.inl (ENNReal.natCast_ne_top _)),
    ENNReal.inv_mul_le_iff (mul_ne_zero (by norm_num) hC) (by finiteness)]
  exact_mod_cast s.board_bound j

/-- The stationary measure of these same charts puts mass at least `δ` on a hot root. -/
theorem intensity : s.δ ≤ (RankLaw27.μ s.side s.c : Measure (World Unit D K)) {ω | tagHot ω 0 = 1} :=
  RankLaw27.intensity s.side s.c (Eventually.of_forall s.hot_density)

theorem intensity_pos : 0 < (RankLaw27.μ s.side s.c : Measure (World Unit D K)) {ω | tagHot ω 0 = 1} :=
  s.δ_pos.trans_le s.intensity

end Data
end
end Erdos101.WebSequence3
