import Submission.Grid

/-!
# A linear-size discrete convexity certificate

`E97Cert.exposes` takes only coordinate enclosures as input. Its functional at
`i` is the outward normal to the chord from the preceding to the following
grid point. The integer score must drop by more than `4 * (|a| + |b|)` to
survive the possible coordinate errors at both sites.

The two x-monotone chains meet at indices 447 and 18. Orient each from left
to right, and reflect the lower chain vertically, so that both bend down.
On such a chain the scores of an upward-pointing normal are unimodal. For an
interior point it therefore suffices to check its two neighbors (which tie).
On the opposite chain the same normal points down and the maximum is at an
endpoint. For the two shared endpoints we simply sweep the grid directly.
-/

namespace E97Cert.Exp

abbrev Point := ℤ × ℤ

def dot (w p : Point) : ℤ := w.1 * p.1 + w.2 * p.2

/-- Total possible loss comparing two points with coordinate errors at most two. -/
def margin (w : Point) : ℤ := 4 * (|w.1| + |w.2|)

/-- Upward normal to the chord in the increasing-x chart. -/
private def chord (p r : Point) : Point := (p.2 - r.2, r.1 - p.1)

/-- Twice the (clockwise) area of the triangle. -/
private def bend (p q r : Point) : ℤ :=
  (q.2 - p.2) * (r.1 - q.1) - (q.1 - p.1) * (r.2 - q.2)

private def check (p q r : Point) : Bool :=
  decide (p.1 < q.1 ∧ q.1 < r.1 ∧ margin (chord p r) < bend p q r)

/-- `N` counts edges; both 0 and `N` are vertex indices. -/
private def Good (f : ℕ → Point) (N : ℕ) : Prop :=
  ∀ k, k + 1 < N → check (f k) (f (k + 1)) (f (k + 2)) = true

private theorem margin_nonneg (w : Point) : 0 ≤ margin w := by unfold margin; positivity

private theorem walk {α : Type*} [Preorder α] {f : ℕ → α} {i j : ℕ} (hij : i ≤ j)
    (h : ∀ t, i ≤ t → t < j → f t ≤ f (t + 1)) : f i ≤ f j := by
  induction hij with
  | refl => exact le_rfl
  | step hle ih => exact (ih fun t h₁ h₂ => h t h₁ (by omega)).trans (h _ hle (by omega))

/-- The set of edges along which the score rises is an initial segment. -/
private def Cap (N : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ ⦃i j⦄, i ≤ j → j < N → s j ≤ s (j + 1) → s i ≤ s (i + 1)

private theorem cap_prefix {N} {s : ℕ → ℤ} (H : Cap N s) {j t}
    (hjt : j ≤ t) (ht : t < N) (h : s t ≤ s (t + 1)) : s j ≤ s t :=
  walk hjt fun _ _ h' => H h'.le ht h

private theorem cap_suffix {N} {s : ℕ → ℤ} (H : Cap N s) {u t j}
    (hut : u ≤ t) (htj : t ≤ j) (hj : j ≤ N) (h : ¬ s u ≤ s (u + 1)) : s j ≤ s t :=
  walk (α := ℤᵒᵈ) (f := s) htj fun _ h₁ h₂ =>
    le_of_not_ge fun h' => h (H (hut.trans h₁) (lt_of_lt_of_le h₂ hj) h')

/-- Cross multiplication of the consecutive edge slopes, without division. -/
private theorem rise_left {w p q r : Point} (h : check p q r = true) (hw : 0 ≤ w.2)
    (hqr : dot w q ≤ dot w r) : dot w p ≤ dot w q := by
  obtain ⟨hp, hq, harea⟩ := of_decide_eq_true (p := _ ∧ _ ∧ _) h
  have hcross : (dot w r - dot w q) * (q.1 - p.1) ≤ (dot w q - dot w p) * (r.1 - q.1) := by
    have id : (dot w q - dot w p) * (r.1 - q.1) - (dot w r - dot w q) * (q.1 - p.1) =
        w.2 * bend p q r := by unfold dot bend; ring
    exact sub_nonneg.mp (id ▸ mul_nonneg hw ((margin_nonneg _).trans harea.le))
  exact sub_nonneg.mp <| (mul_nonneg_iff_of_pos_right (sub_pos.mpr hq)).mp
    ((mul_nonneg (sub_nonneg.mpr hqr) (sub_nonneg.mpr hp.le)).trans hcross)

private theorem cap {f N} (H : Good f N) (w : Point) (hw : 0 ≤ w.2) :
    Cap N (fun i => dot w (f i)) := by
  intro i j hij hj
  exact walk (α := Propᵒᵈ) (f := fun k => dot w (f k) ≤ dot w (f (k + 1))) hij
    fun k _ hk => rise_left (H k (by omega)) hw

private theorem chord_pos {f N} (H : Good f N) {k} (hk : k + 1 < N) :
    0 < (chord (f k) (f (k + 2))).2 := by
  obtain ⟨hp, hq, _⟩ := of_decide_eq_true (p := _ ∧ _ ∧ _) (H k hk)
  exact sub_pos.mpr (hp.trans hq)

/-- On its own chain the chord normal loses at least the local gap everywhere
away from the central vertex. Its scores at the two neighbors are equal. -/
private theorem own_gap {f N} (H : Good f N) {k} (hk : k + 1 < N) {j} (hj : j ≤ N) (hne : j ≠ k + 1) :
    let w := chord (f k) (f (k + 2))
    margin w < dot w (f (k + 1)) - dot w (f j) := by
  let w := chord (f k) (f (k + 2))
  let s := fun t => dot w (f t)
  change margin w < s (k + 1) - s j
  have Hs : Cap N s := cap H w (chord_pos H hk).le
  have eq₁ : s (k + 1) - s k = bend (f k) (f (k + 1)) (f (k + 2)) := by
    dsimp [s, w, chord, dot, bend]; ring
  have eq₂ : s (k + 2) = s k := by dsimp [s, w, chord, dot]; ring
  obtain ⟨_, _, hm⟩ := of_decide_eq_true (p := _ ∧ _ ∧ _) (H k hk)
  have hh : margin w < s (k + 1) - s k := eq₁.symm ▸ hm
  have hpeak : s k < s (k + 1) := sub_pos.mp ((margin_nonneg w).trans_lt hh)
  by_cases h : j ≤ k
  · exact hh.trans_le <| sub_le_sub_left (cap_prefix Hs h (by omega) hpeak.le) _
  · have hj' : s j ≤ s (k + 2) :=
      cap_suffix (u := k + 1) Hs (by omega) (by omega) hj (by simpa only [eq₂] using hpeak.not_ge)
    exact hh.trans_le <| sub_le_sub_left (hj'.trans_eq eq₂) _

/-- Viewed with a downward-pointing normal, the *other* concave chart has its
maximum at one of the two endpoints. -/
private theorem other_le {f N} (H : Good f N) (w : Point) (hw : w.2 ≤ 0) {j} (hj : j ≤ N) :
    dot w (f j) ≤ dot w (f 0) ∨ dot w (f j) ≤ dot w (f N) := by
  let v : Point := (-w.1, -w.2)
  let s := fun t => dot v (f t)
  have Hs : Cap N s := cap H v (neg_nonneg.mpr hw)
  have hs (t) : s t = -(dot w (f t)) := by dsimp [s, v, dot]; ring
  suffices s 0 ≤ s j ∨ s N ≤ s j by simpa only [hs, neg_le_neg_iff] using this
  by_cases hj' : j = N
  · exact Or.inr ((congrArg s hj').symm.le)
  by_cases h : s j ≤ s (j + 1)
  · exact Or.inl (cap_prefix Hs (Nat.zero_le _) (by omega) h)
  · exact Or.inr (cap_suffix Hs le_rfl hj le_rfl h)

/- The two chains of the published grid. -/

def point (i : ℕ) : Point := grid[i]!

/-- Exterior normal, with the neighboring indices interpreted cyclically. -/
def normal (i : ℕ) : Point := chord (point ((i + 1) % 672)) (point ((i + 671) % 672))

private def flip (p : Point) : Point := (p.1, -p.2)

private def chart (s : Bool) (p : Point) : Point := if s then p else flip p

private def edges : Bool → ℕ | true => 429 | false => 243

-- Both chains start at 447 and end at 18. Reflect the lower chain vertically
-- to make it bend down as well.
private def idx : Bool → ℕ → ℕ
  | true, k => 18 + (429 - k)
  | false, k => (447 + k) % 672

private def chain (s : Bool) (k : ℕ) := chart s (point (idx s k))

private theorem idx_start (s : Bool) : idx s 0 = 447 := by cases s <;> decide
private theorem idx_end (s : Bool) : idx s (edges s) = 18 := by cases s <;> decide

private theorem locate (j : ℕ) (hj : j < 672) : ∃ s k, k ≤ edges s ∧ idx s k = j := by
  by_cases h : j < 18
  · refine ⟨false, j + 225, ?_, ?_⟩
    · change j + 225 ≤ 243; omega
    · dsimp [idx]; omega
  by_cases h' : j ≤ 447
  · refine ⟨true, 447 - j, ?_, ?_⟩
    · change 447 - j ≤ 429; omega
    · dsimp [idx]; omega
  · refine ⟨false, j - 447, ?_, ?_⟩
    · change j - 447 ≤ 243; omega
    · dsimp [idx]; omega

private def table (a : Array Point) : Bool → List Point
  | true => ((a.toList.drop 18).take 430).reverse
  | false => ((a.toList.drop 447) ++ a.toList.take 19).map flip

private theorem grid_size : grid.size = 672 := by decide +kernel

private theorem length_table {a : Array Point} (ha : a.size = 672) (s : Bool) :
    (table a s).length = edges s + 1 := by cases s <;> simp [table, edges, ha]

set_option maxRecDepth 6000 in
private theorem chart_get (a : Array Point) (ha : a.size = 672) (s : Bool) (k : ℕ) (hk : k ≤ edges s) :
    (table a s)[k]! = chart s (a[idx s k]!) := by
  have hb : k < (table a s).length := by rw [length_table ha]; omega
  rw [getElem!_pos (table a s) k hb]
  cases s with
  | true =>
    change k ≤ 429 at hk
    have hg : 18 + (429 - k) < a.size := by omega
    simp only [table, List.getElem_reverse, List.getElem_take, List.getElem_drop, List.length_take,
      List.length_drop, Array.length_toList, Array.getElem_toList, chart, idx,
      getElem!_pos a (18 + (429 - k)) hg]
    congr 1; omega
  | false =>
    change k ≤ 243 at hk
    have hlen : (a.toList.drop 447).length = 225 := by simp [ha]
    simp only [table, List.getElem_map, chart, Bool.false_eq_true, if_false, idx]
    by_cases h : k < 225
    · have hg : 447 + k < a.size := by omega
      rw [Nat.mod_eq_of_lt (show 447 + k < 672 by omega), getElem!_pos a (447 + k) hg,
        List.getElem_append_left (as := a.toList.drop 447) (i := k) (by omega),
        List.getElem_drop, Array.getElem_toList]
    · have hg : k - 225 < a.size := by omega
      rw [show (447 + k) % 672 = k - 225 by omega, getElem!_pos a (k - 225) hg,
        List.getElem_append_right (as := a.toList.drop 447) (i := k) (by omega),
        List.getElem_take, Array.getElem_toList]
      congr 2; omega

private theorem table_get (s : Bool) (k : ℕ) (hk : k ≤ edges s) : (table grid s)[k]! = chain s k :=
  chart_get grid grid_size s k hk

private def scan (l : List Point) : Bool :=
  ((l.zip (l.drop 1)).zip (l.drop 2)).all (fun ((p, q), r) => check p q r)

private theorem scan_at {l : List Point} {i : ℕ} (hi : i + 2 < l.length) (h : scan l = true) :
    check l[i]! l[i + 1]! l[i + 2]! = true := by
  have hb : i < ((l.zip (l.drop 1)).zip (l.drop 2)).length := by
    simp only [List.length_zip, List.length_drop]; omega
  unfold scan at h
  have hv := List.all_eq_true.mp h _ (List.getElem_mem hb)
  simpa only [List.getElem_zip, List.getElem_drop, Nat.add_comm 1 i, Nat.add_comm 2 i,
    getElem!_pos l i (by omega), getElem!_pos l (i + 1) (by omega), getElem!_pos l (i + 2) hi] using hv

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem scans : ∀ s, scan (table grid s) = true := by decide +kernel

private theorem chains_good (s : Bool) : Good (chain s) (edges s) := by
  intro k hk
  have h := scan_at (l := table grid s) (i := k) (by rw [length_table grid_size]; omega) (scans s)
  simpa only [table_get s k (by omega), table_get s (k + 1) (by omega), table_get s (k + 2) (by omega)] using h

private theorem margin_chart (s : Bool) (w : Point) : margin (chart s w) = margin w := by
  cases s <;> simp [margin, chart, flip]

private theorem score_own (s : Bool) (w : Point) (t : ℕ) :
    dot w (chain s t) = dot (chart s w) (point (idx s t)) := by
  cases s <;> simp [dot, chain, chart, flip]

private theorem score_other (s : Bool) (w : Point) (t : ℕ) :
    dot (flip w) (chain (!s) t) = dot (chart s w) (point (idx (!s) t)) := by
  cases s <;> simp [dot, chain, chart, flip]

private theorem interior_normal (s : Bool) (k : ℕ) (hk : k + 1 < edges s) :
    normal (idx s (k + 1)) = chart s (chord (chain s k) (chain s (k + 2))) := by
  cases s with
  | true =>
    change k + 1 < 429 at hk
    have hn : (idx true (k + 1) + 1) % 672 = idx true k := by dsimp [idx]; omega
    have hp : (idx true (k + 1) + 671) % 672 = idx true (k + 2) := by dsimp [idx]; omega
    simp [normal, hn, hp, chain, chart]
  | false =>
    change k + 1 < 243 at hk
    have hn : (idx false (k + 1) + 1) % 672 = idx false (k + 2) := by dsimp [idx]; omega
    have hp : (idx false (k + 1) + 671) % 672 = idx false k := by dsimp [idx]; omega
    rw [normal, hn, hp]
    simp [chain, chart, chord, flip, sub_eq_add_neg, add_comm]

private def Gap (i : ℕ) : Prop := ∀ j, j < 672 → j ≠ i →
  margin (normal i) < dot (normal i) (point i) - dot (normal i) (point j)

private theorem interior_gap (s : Bool) (k : ℕ) (hk : k + 1 < edges s) : Gap (idx s (k + 1)) := by
  let w := chord (chain s k) (chain s (k + 2))
  unfold Gap
  rw [interior_normal s k hk]
  have own (t : ℕ) (ht : t ≤ edges s) (hne : t ≠ k + 1) :
      margin (chart s w) < dot (chart s w) (point (idx s (k + 1))) - dot (chart s w) (point (idx s t)) := by
    rw [margin_chart, ← score_own, ← score_own]
    exact own_gap (chains_good s) hk ht hne
  intro j hj hji
  obtain ⟨c, t, ht, rfl⟩ := locate j hj
  by_cases he : c = s
  · subst c; exact own t ht fun e => hji (congrArg (idx s) e)
  have he' : c = !s := by cases c <;> cases s <;> simp_all
  subst c
  have hb : (flip w).2 ≤ 0 := neg_nonpos.mpr (chord_pos (chains_good s) hk).le
  have H := other_le (chains_good (!s)) (flip w) hb ht
  simp only [score_other, idx_start, idx_end] at H
  rcases H with left | right
  · have E := own 0 (Nat.zero_le _) (by omega)
    rw [idx_start] at E
    exact E.trans_le (sub_le_sub_left left _)
  · have E := own (edges s) le_rfl (by omega)
    rw [idx_end] at E
    exact E.trans_le (sub_le_sub_left right _)

-- At the shared tips there is no interior triple in either chart.
private def tipScan (i : ℕ) : Bool :=
  let w := normal i
  let bound := dot w (point i) - margin w
  grid.toList.zipIdx.all fun (p, j) => j == i || decide (dot w p < bound)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem tips : tipScan 447 = true ∧ tipScan 18 = true := by decide +kernel

private theorem tip_gap {i : ℕ} (H : tipScan i = true) : Gap i := by
  intro j hj hne
  have hg : j < grid.size := grid_size.symm ▸ hj
  have hb : j < grid.toList.zipIdx.length := by simpa using hg
  unfold tipScan at H
  have ht := List.all_eq_true.mp H _ (List.getElem_mem hb)
  simp only [List.getElem_zipIdx, Array.getElem_toList, Nat.zero_add, beq_eq_false_iff_ne.mpr hne,
    Bool.false_or, decide_eq_true_eq] at ht
  unfold point at ht ⊢
  rw [getElem!_pos grid j hg]
  omega

/-- The neighboring-chord normal has a robust strict integer gap at every vertex. -/
theorem gridGap (i : ℕ) (hi : i < 672) : ∀ j, j < 672 → j ≠ i →
    margin (normal i) < dot (normal i) (point i) - dot (normal i) (point j) := by
  change Gap i
  obtain ⟨s, t, ht, rfl⟩ := locate i hi
  by_cases h₀ : t = 0
  · rw [h₀, idx_start]; exact tip_gap tips.1
  by_cases hN : t = edges s
  · rw [hN, idx_end]; exact tip_gap tips.2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀
  exact interior_gap s k (by omega)

end E97Cert.Exp

/- Transfer the strict gaps to the enclosed real coordinates. -/

namespace E97Cert

private theorem projection_error (a b s x y X Y : ℝ) (hx : |s * x - X| ≤ 2) (hy : |s * y - Y| ≤ 2) :
    |s * (a * x + b * y) - (a * X + b * Y)| ≤ 2 * (|a| + |b|) := by
  calc
    _ = |a * (s * x - X) + b * (s * y - Y)| := by congr 1; ring
    _ ≤ |a * (s * x - X)| + |b * (s * y - Y)| := abs_add_le _ _
    _ = |a| * |s * x - X| + |b| * |s * y - Y| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * 2 + |b| * 2 := add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    _ = _ := by ring

/-- Every one of the 672 sites is strictly exposed by a real linear functional. -/
theorem exposes (bounds : ∀ (n : Nat), n < 672 →
    |(scale : ℝ) * (vertex n).re - (gx n : ℝ)| ≤ 2 ∧ |(scale : ℝ) * (vertex n).im - (gy n : ℝ)| ≤ 2)
    (i : Nat) (hi : i < 672) : ∃ a b : ℝ, ∀ j : Nat, j < 672 → j ≠ i →
    a * (vertex j).re + b * (vertex j).im < a * (vertex i).re + b * (vertex i).im := by
  let w := Exp.normal i
  refine ⟨w.1, w.2, fun j hj hne => ?_⟩
  have hZ := Exp.gridGap i hi j hj hne
  change 4 * (|w.1| + |w.2|) < (w.1 * gx i + w.2 * gy i) - (w.1 * gx j + w.2 * gy j) at hZ
  have hR : 4 * (|(w.1 : ℝ)| + |(w.2 : ℝ)|) < ((w.1 : ℝ) * gx i + (w.2 : ℝ) * gy i) -
      ((w.1 : ℝ) * gx j + (w.2 : ℝ) * gy j) := by exact_mod_cast hZ
  have err (k : ℕ) (hk : k < 672) := projection_error w.1 w.2 _ _ _ _ _ (bounds k hk).1 (bounds k hk).2
  have hs : (0 : ℝ) < scale := by exact_mod_cast (show (0 : ℤ) < scale by decide +kernel)
  apply (mul_lt_mul_iff_right₀ hs).mp
  linarith only [hR, (abs_le.mp (err i hi)).1, (abs_le.mp (err j hj)).2]

end E97Cert
