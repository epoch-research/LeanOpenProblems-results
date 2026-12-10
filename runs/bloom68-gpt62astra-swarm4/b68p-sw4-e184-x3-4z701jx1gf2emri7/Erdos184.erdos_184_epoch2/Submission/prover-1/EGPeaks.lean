import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Iterate
import Mathlib.Tactic.Ring

/-!
# Peak selection and integer scales

Numerical bookkeeping for a sequence of extraction rounds. A sum over `range r`
charges rounds `0, …, r - 1`. Thus `range (j + K + 1)` includes the peak and
all `K` subsequent rounds. No graph or extraction hypothesis is needed here.
-/

namespace Erdos184.EG

open Finset

/-- Extending a prefix by at most `K` terms, each at most `M`, costs at most `K*M`. -/
private theorem prefix_extend {u : ℕ → ℕ} {a b K M : ℕ} (hab : a ≤ b) (hb : b ≤ a + K)
    (hu : ∀ i, a ≤ i → i < b → u i ≤ M) :
    (∑ i ∈ range b, u i) ≤ (∑ i ∈ range a, u i) + K * M := by
  rw [← sum_range_add_sum_Ico u hab]
  apply Nat.add_le_add_left
  calc
    (∑ i ∈ Ico a b, u i) ≤ (Ico a b).card • M :=
      sum_le_card_nsmul _ _ _ fun i hi ↦ hu i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
    _ ≤ K * M := by
      simpa only [Nat.card_Ico, nsmul_eq_mul, Nat.cast_id] using
        Nat.mul_le_mul_right M (show b - a ≤ K by omega)

/-- There is a peak whose prefix through the peak itself costs at most `2*K*u j`.
If there is a full window of `K` further rounds, none of them doubles `u j` strictly.
There is no lower bound on the entries (in particular, the sequence may be all zero). -/
theorem exists_peak_window (u : ℕ → ℕ) {R K : ℕ} (hR : 0 < R) (hK : 1 ≤ K) :
    ∃ j < R, (∑ i ∈ range (j + 1), u i) ≤ 2 * K * u j ∧
      (j + K < R → ∀ i, j < i → i ≤ j + K → u i ≤ 2 * u j) := by
  -- Instead of recursing on jumps, take the last index satisfying the jump invariant.
  let good := (range R).filter (fun j ↦ (∑ i ∈ range (j + 1), u i) ≤ 2 * K * u j)
  have h0 : 0 ∈ good := by
    refine mem_filter.mpr ⟨mem_range.mpr hR, ?_⟩
    simpa using Nat.le_mul_of_pos_left (u 0) (show 0 < 2 * K by omega)
  obtain ⟨j, hj, hlast⟩ := good.exists_max_image id ⟨0, h0⟩
  obtain ⟨hjR, hjcost⟩ := mem_filter.mp hj
  refine ⟨j, mem_range.mp hjR, hjcost, ?_⟩
  intro hfull i hji hik
  -- If the next window has a strict doubling, its maximum is a valid jump.
  let win := Ioc j (j + K)
  have hi : i ∈ win := mem_Ioc.mpr ⟨hji, hik⟩
  obtain ⟨m, hm, hmax⟩ := win.exists_max_image u ⟨i, hi⟩
  obtain ⟨hjm, hmk⟩ := mem_Ioc.mp hm
  by_contra! hdouble
  have hpay : 2 * K * u j ≤ K * u m := calc
    2 * K * u j = K * (2 * u j) := by ring
    _ ≤ K * u m := Nat.mul_le_mul_left _ (hdouble.le.trans (hmax i hi))
  have hmGood : m ∈ good := by
    refine mem_filter.mpr ⟨mem_range.mpr (hmk.trans_lt hfull), ?_⟩
    calc
      (∑ i ∈ range (m + 1), u i) ≤ (∑ i ∈ range (j + 1), u i) + K * u m := by
        apply prefix_extend (by omega) (by omega)
        intro x hx₁ hx₂
        exact hmax x (mem_Ioc.mpr ⟨by omega, by omega⟩)
      _ ≤ K * u m + K * u m := Nat.add_le_add_right (hjcost.trans hpay) _
      _ = 2 * K * u m := by ring
  exact hjm.not_ge (hlast m hmGood)

/-- Select a terminal peak (fewer than `K` further rounds), or a successful prefix
ending after exactly `K` further rounds. The terminal bound charges **all** rounds;
the successful bound includes round `j + K`. An actual peak requires `0 < R`. -/
theorem exists_peak_prefix (u : ℕ → ℕ) {n R K : ℕ} (hR : 0 < R) (hK : 1 ≤ K)
    (hu : ∀ i < R, u i ≤ n) :
    ∃ j < R,
      (R ≤ j + K ∧ (∑ i ∈ range R, u i) ≤ 3 * K * n) ∨
      (j + K < R ∧ (∑ i ∈ range (j + K + 1), u i) ≤ 4 * K * u j) := by
  obtain ⟨j, hj, hpay, hflat⟩ := exists_peak_window u hR hK
  refine ⟨j, hj, ?_⟩
  by_cases hwin : j + K < R
  · refine Or.inr ⟨hwin, ?_⟩
    calc
      (∑ i ∈ range (j + K + 1), u i) ≤ (∑ i ∈ range (j + 1), u i) + K * (2 * u j) := by
        apply prefix_extend (by omega) (by omega)
        intro i hi hi'
        exact hflat hwin i (by omega) (by omega)
      _ ≤ 2 * K * u j + K * (2 * u j) := Nat.add_le_add_right hpay _
      _ = 4 * K * u j := by ring
  · refine Or.inl ⟨by omega, ?_⟩
    calc
      (∑ i ∈ range R, u i) ≤ (∑ i ∈ range (j + 1), u i) + K * n :=
        prefix_extend (by omega) (by omega) (fun i _ hi ↦ hu i hi)
      _ ≤ 2 * K * n + K * n := Nat.add_le_add_right (hpay.trans (Nat.mul_le_mul_left _ (hu j hj))) _
      _ = 3 * K * n := by ring

/-! ## Integer log-scales -/

/-- One extraction step on the integer exponent, so the scale `b^t` becomes `b^(down t)`. -/
def down (t : ℕ) : ℕ := t - t / 2500

theorem down_le (t : ℕ) : down t ≤ t := Nat.sub_le ..

theorem down_lt {t : ℕ} (ht : 10000 ≤ t) : down t < t := by
  unfold down
  omega

/-- Even with rounding, the next input capacity covers the previous weak output. -/
theorem down_lower (t : ℕ) : 9995 * t ≤ 10000 * down t := by
  unfold down
  omega

/-- Above the cutoff the log-scale decays geometrically. -/
theorem down_upper {t : ℕ} (ht : 10000 ≤ t) : 10000 * down t ≤ 9998 * t := by
  unfold down
  omega

theorem down_iterate_antitone (t : ℕ) : Antitone fun i ↦ down^[i] t :=
  fun _ _ hij ↦ Function.antitone_iterate_of_le_id (f := down) down_le hij t

/-- Start a window of `r` steps at index `j` of an already running schedule. -/
theorem down_iterate_add (t j r : ℕ) : down^[j + r] t = down^[r] (down^[j] t) := by
  rw [Nat.add_comm j r, Function.iterate_add_apply]

/-- A finite schedule of large rounds, ending at the first scale below `L`.
This allows `R = 0` if the starting scale is already small. -/
theorem exists_down_cutoff (t L : ℕ) (hL : 10000 ≤ L) :
    ∃ R : ℕ, (∀ i < R, L ≤ down^[i] t) ∧ down^[R] t < L := by
  have h : ∃ r : ℕ, down^[r] t < L := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases hsmall : t < L
      · exact ⟨0, hsmall⟩
      · obtain ⟨r, hr⟩ := ih (down t) (down_lt (hL.trans (Nat.le_of_not_lt hsmall)))
        exact ⟨r + 1, hr⟩
  exact ⟨Nat.find h, fun i hi ↦ Nat.le_of_not_lt (Nat.find_min h hi), Nat.find_spec h⟩

/-- Charge every step to the *last* exponent: above the threshold each step loses
at least the current exponent divided by 5000 (as a rational bound). -/
private theorem down_iterate_budget (t r : ℕ) (hs : ∀ i < r, 10000 ≤ down^[i] t) :
    r * down^[r] t + 5000 * down^[r] t ≤ 5000 * t := by
  induction r with
  | zero => simp
  | succ r ih =>
    let x := down^[r] t
    let y := down^[r + 1] t
    have hyx : y ≤ x := down_iterate_antitone t (Nat.le_succ _)
    have hup := down_upper (t := x) (hs r (Nat.lt_succ_self _))
    have hstep : 5000 * y + x ≤ 5000 * x := by
      have hy : y = down x := Function.iterate_succ_apply' down r t
      rw [hy]
      omega
    calc
      (r + 1) * y + 5000 * y = r * y + (5000 * y + y) := by ring
      _ ≤ r * x + (5000 * y + x) :=
        Nat.add_le_add (Nat.mul_le_mul_left r hyx) (Nat.add_le_add_left hyx _)
      _ ≤ r * x + 5000 * x := Nat.add_le_add_left hstep _
      _ ≤ 5000 * t := ih (fun i hi ↦ hs i (hi.trans (Nat.lt_succ_self _)))

/-- A block of 5000 large rounds halves the integer exponent. Only the *inputs*
of the steps must be large, not the scale after the last step. -/
theorem down_iterate_half {t : ℕ} (hs : ∀ i < 5000, 10000 ≤ down^[i] t) :
    2 * down^[5000] t ≤ t := by
  have h := down_iterate_budget t 5000 hs
  omega

/-- `p` complete large blocks gain a factor `2^p` in the exponent. -/
theorem down_iterate_blocks (p t : ℕ) (hs : ∀ i < 5000 * p, 10000 ≤ down^[i] t) :
    2 ^ p * down^[5000 * p] t ≤ t := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hhalf : 2 * down^[5000] (down^[5000 * p] t) ≤ down^[5000 * p] t := by
      apply down_iterate_half
      intro i hi
      rw [← down_iterate_add]
      apply hs
      omega
    calc
      2 ^ (p + 1) * down^[5000 * (p + 1)] t =
          2 ^ p * (2 * down^[5000] (down^[5000 * p] t)) := by
        rw [pow_succ, Nat.mul_succ 5000 p, down_iterate_add, Nat.mul_assoc]
      _ ≤ 2 ^ p * down^[5000 * p] t := Nat.mul_le_mul_left _ hhalf
      _ ≤ t := ih (fun i hi ↦ hs i (by omega))

/-- The absolute number of further rounds inspected from a candidate peak. -/
def peakK : ℕ := 60000

theorem one_le_peakK : 1 ≤ peakK := by decide

/-- `peakK + 1` large input rounds shrink `t` to at most `t/2500`.
Since iterates are nonincreasing it suffices to check the **last input**, at `peakK`. -/
theorem down_iterate_peak {t : ℕ} (ht : 10000 ≤ down^[peakK] t) :
    down^[peakK + 1] t ≤ t / 2500 := by
  have hs : ∀ i < 5000 * 12, 10000 ≤ down^[i] t := by
    intro i hi
    apply ht.trans (down_iterate_antitone t ?_)
    exact hi.le
  have hblocks : 2 ^ 12 * down^[peakK] t ≤ t := down_iterate_blocks 12 t hs
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2500)).mpr
  calc
    down^[peakK + 1] t * 2500 = 2500 * down^[peakK + 1] t := Nat.mul_comm ..
    _ ≤ 2 ^ 12 * down^[peakK] t :=
      Nat.mul_le_mul (by decide) (down_iterate_antitone t (Nat.le_succ _))
    _ ≤ t := hblocks

/-- Existential form independent of the particular choice of window length. -/
theorem exists_down_window :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, (∀ i < K + 1, 10000 ≤ down^[i] t) →
      down^[K + 1] t ≤ t / 2500 :=
  ⟨peakK, one_le_peakK, fun _ hs ↦ down_iterate_peak (hs _ (Nat.lt_succ_self _))⟩

/-- Power form of `down_lower`, for feeding a weak residual to the next extraction. -/
theorem pow_down_covers {b : ℕ} (hb : 0 < b) (t : ℕ) :
    (b ^ t) ^ 9995 ≤ (b ^ down t) ^ 10000 := by
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right hb (by simpa only [Nat.mul_comm] using down_lower t)

/-- The ordinary input capacity after the prefix is at most the fourth power of
its peak scale. In applications `b = 2`. -/
theorem pow_down_peak {b t : ℕ} (hb : 0 < b) (ht : 10000 ≤ down^[peakK] t) :
    (b ^ (down^[peakK + 1] t)) ^ 10000 ≤ (b ^ t) ^ 4 := by
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  apply Nat.pow_le_pow_right hb
  have h := down_iterate_peak ht
  omega

/-- Direct residual bound for a successful prefix starting its window at `j`.
`hm` is the last round's weak-size bound, and the conclusion uses `T_peak = b^(t_j)`.
We do not require the exponent *after* round `j+peakK` to be large. -/
theorem peak_residual_le {b t j n m : ℕ} (hb : 0 < b) (ht : 10000 ≤ down^[j + peakK] t)
    (hm : m ≤ n * (b ^ (down^[j + peakK] t)) ^ 9995) :
    m ≤ n * (b ^ (down^[j] t)) ^ 4 := by
  rw [down_iterate_add t j peakK] at ht hm
  have hsmall := down_iterate_peak ht
  rw [Function.iterate_succ_apply' down peakK (down^[j] t)] at hsmall
  have hcover := down_lower (down^[peakK] (down^[j] t))
  apply hm.trans (Nat.mul_le_mul_left n ?_)
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right hb (by omega)

end Erdos184.EG
