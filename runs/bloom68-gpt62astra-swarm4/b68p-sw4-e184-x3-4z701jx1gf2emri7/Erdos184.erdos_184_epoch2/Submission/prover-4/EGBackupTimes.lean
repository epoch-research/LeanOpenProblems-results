import Submission.EGBackupDefs

/-!
# Time scales and dyadic reserves for the backup ledger

At exponent `q` we drop by `q / 2500`. As long as the end of a block of 5,000
steps is still active, the exponent at least halves over the block. Twelve
blocks therefore give the `Itinerary.window` inequality with `K = 60000`.

Peak selection is independent of the clock: we take the last index for which
the prefix is small relative to its height. Finally we account for each
charged time in `reserve`; a drop of at least two leaves one spare level for
the residual problem.
-/

namespace Erdos184.EG.BackupLedger

open Finset

/- The exponent itinerary -/

private def down (q : ℕ) : ℕ := q - q / 2500
private def clock (t i : ℕ) : ℕ := down^[i] t

private lemma clock_succ (t i : ℕ) : clock t (i + 1) = down (clock t i) :=
  Function.iterate_succ_apply' ..

private lemma clock_antitone (t : ℕ) : Antitone (clock t) :=
  antitone_nat_of_succ_le fun i ↦ by rw [clock_succ, down]; exact Nat.sub_le ..

private lemma exists_inactive (t L : ℕ) (hL : 10000 ≤ L) : ∃ i, clock t i < L := by
  by_contra! hall
  have prog (i : ℕ) : clock t i + i ≤ t := by
    induction i with
    | zero => simp [clock]
    | succ i ih =>
      have := hall i
      rw [clock_succ, down]
      omega
  have := prog (t + 1)
  omega

private lemma down_drop {q : ℕ} (h : 10000 ≤ q) : down q + 2 ≤ q := by unfold down; omega

private lemma down_cap (q : ℕ) : (2 ^ q : ℕ) ^ 9995 ≤ (2 ^ down q) ^ 10000 := by
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold down
  omega

/-- Over a block, every decrement is at least the decrement at the final level. -/
private lemma clock_loss (t j m : ℕ) :
    clock t (j + m) + m * (clock t (j + m) / 2500) ≤ clock t j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdec := clock_antitone t (Nat.le_succ (j + m))
    have hdiv := Nat.div_le_div_right (c := 2500) hdec
    have hmul := Nat.mul_le_mul_left m hdiv
    have heq : clock t (j + m).succ + clock t (j + m) / 2500 = clock t (j + m) := by
      rw [clock_succ, down, Nat.sub_add_cancel (Nat.div_le_self _ _)]
    rw [Nat.add_succ, Nat.succ_mul]
    omega

private lemma half_block (t j : ℕ) (h : 10000 ≤ clock t (j + 5000)) :
    2 * clock t (j + 5000) ≤ clock t j := by
  have := clock_loss t j 5000
  omega

private lemma clock_blocks (t j d : ℕ) (h : 10000 ≤ clock t (j + 5000 * d)) :
    2 ^ d * clock t (j + 5000 * d) ≤ clock t j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show j + 5000 * (d + 1) = j + 5000 * d + 5000 by omega] at h ⊢
    have hh := half_block t (j + 5000 * d) h
    have hprev := clock_antitone t (Nat.le_add_right (j + 5000 * d) 5000)
    rw [pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hh).trans (ih (h.trans hprev))

private lemma clock_window (t j : ℕ) (h : 10000 ≤ clock t (j + 60000)) :
    (2 ^ clock t (j + 60000) : ℕ) ^ 9995 ≤ (2 ^ clock t j) ^ 4 := by
  have hb := clock_blocks t j 12 h
  change 4096 * clock t (j + 60000) ≤ clock t j at hb
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

/-- Drop by `q / 2500` at level `q`, stopping at the first time below `L`.
Every active 5,000-step block halves the exponent, so twelve such blocks suffice. -/
theorem itinerary_60000 (t L : ℕ) (hL : 10000 ≤ L) : Nonempty (Itinerary t L 60000) := by
  let ex := exists_inactive t L hL
  let R := Nat.find ex
  have active (i : ℕ) (hi : i < R) : L ≤ clock t i := Nat.le_of_not_lt (Nat.find_min ex hi)
  refine ⟨{ count := R, time := clock t, start := rfl, done_ := Nat.find_spec ex,
            active := active, drop := ?_, nextCap := ?_, window := ?_ }⟩
  · intro i hi
    rw [clock_succ]
    exact down_drop (hL.trans (active i hi))
  · intro i _
    rw [clock_succ]
    exact down_cap _
  · intro j hj
    exact clock_window t j (hL.trans (active _ hj))

/-- There is one finite window length working for every starting time and large cutoff. -/
theorem exists_itinerary : ∃ K : ℕ, 1 ≤ K ∧ ∀ t L : ℕ, 10000 ≤ L → Nonempty (Itinerary t L K) :=
  ⟨60000, by decide, itinerary_60000⟩

/- Finite peak selection -/

/-- Appending a bounded interval to a prefix costs at most its length times the bound. -/
private lemma prefix_le_of_interval (u : ℕ → ℕ) {a b k M : ℕ} (hab : a ≤ b) (hk : b ≤ a + k)
    (h : ∀ i, a ≤ i → i < b → u i ≤ M) :
    (∑ i ∈ range b, u i) ≤ (∑ i ∈ range a, u i) + k * M := by
  rw [← sum_range_add_sum_Ico u hab]
  apply Nat.add_le_add_left
  calc
    (∑ i ∈ Ico a b, u i) ≤ ∑ i ∈ Ico a b, M :=
      sum_le_sum fun i hi ↦ h i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
    _ = (b - a) * M := by simp
    _ ≤ k * M := Nat.mul_le_mul_right _ (by omega)

/-- Choose a peak whose entire prefix, including the next `K` entries when available,
can be charged either to its height or to the uniform terminal bound. -/
theorem exists_peak_prefix (u : ℕ → ℕ) {n N K : ℕ} (hN : 0 < N) (hK : 1 ≤ K)
    (hu : ∀ i < N, u i ≤ n) :
    ∃ j < N, (N ≤ j + K ∧ (∑ i ∈ range N, u i) ≤ 3 * K * n) ∨
      (j + K < N ∧ (∑ i ∈ range (j + K + 1), u i) ≤ 4 * K * u j) := by
  classical
  let good := (range N).filter fun j ↦ (∑ i ∈ range (j + 1), u i) ≤ 2 * K * u j
  have hzero : 0 ∈ good := by
    refine mem_filter.mpr ⟨mem_range.mpr hN, ?_⟩
    simpa only [zero_add, sum_range_one, one_mul] using
      Nat.mul_le_mul_right (u 0) (show 1 ≤ 2 * K by omega)
  obtain ⟨j, hj, hlast⟩ := good.exists_max_image id ⟨0, hzero⟩
  obtain ⟨hjN, hpref⟩ := mem_filter.mp hj
  have hjlt := mem_range.mp hjN
  refine ⟨j, hjlt, ?_⟩
  by_cases hend : N ≤ j + K
  · refine Or.inl ⟨hend, ?_⟩
    calc
      _ ≤ (∑ i ∈ range (j + 1), u i) + K * n :=
        prefix_le_of_interval u (by omega) (by omega) fun i _ hi ↦ hu i hi
      _ ≤ 2 * K * n + K * n := Nat.add_le_add_right
        (hpref.trans (Nat.mul_le_mul_left _ (hu j hjlt))) _
      _ = _ := by ring
  · obtain ⟨k, hk, hmax⟩ := (Ioc j (j + K)).exists_max_image u
      ⟨j + 1, mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨hjk, hkend⟩ := mem_Ioc.mp hk
    -- A larger height in the window would give a later good index at its maximum.
    have hpeak : u k ≤ 2 * u j := by
      by_contra! hbig
      have hkg : k ∈ good := by
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        calc
          _ ≤ (∑ i ∈ range (j + 1), u i) + K * u k :=
            prefix_le_of_interval u (by omega) (by omega) fun i hi hi' ↦
              hmax i (mem_Ioc.mpr ⟨by omega, by omega⟩)
          _ ≤ 2 * K * u j + K * u k := Nat.add_le_add_right hpref _
          _ = K * (2 * u j) + K * u k := by ring
          _ ≤ K * u k + K * u k := Nat.add_le_add_right (Nat.mul_le_mul_left K hbig.le) _
          _ = 2 * K * u k := by ring
      exact (not_le_of_gt hjk) (hlast k hkg)
    refine Or.inr ⟨by omega, ?_⟩
    calc
      _ ≤ (∑ i ∈ range (j + 1), u i) + K * (2 * u j) :=
        prefix_le_of_interval u (by omega) (by omega) fun i hi hi' ↦
          (hmax i (mem_Ioc.mpr ⟨by omega, by omega⟩)).trans hpeak
      _ ≤ 2 * K * u j + K * (2 * u j) := Nat.add_le_add_right hpref _
      _ = _ := by ring

/- The dyadic account -/

/-- The truncated dyadic sum costs at most twice the support size. -/
theorem reserve_le (n t : ℕ) : reserve n t ≤ 2 * n := by
  simpa [reserve, Nat.mul_comm] using Nat.geom_sum_le (b := 2) (by decide) n (t + 1)

/-- Shrinking the support size does not increase any reserve. -/
theorem reserve_mono {m n : ℕ} (hmn : m ≤ n) (t : ℕ) : reserve m t ≤ reserve n t :=
  sum_le_sum fun _ _ ↦ Nat.div_le_div_right hmn

/-- Extending the initial range of levels does not decrease the reserve. -/
theorem reserve_mono_time (n : ℕ) {s t : ℕ} (hst : s ≤ t) : reserve n s ≤ reserve n t :=
  sum_le_sum_of_subset (range_subset_range.mpr (Nat.succ_le_succ hst))

/-- Pay for level `q` while leaving every level through `p+1` untouched. -/
private lemma reserve_step (n : ℕ) {p q : ℕ} (hpq : p + 2 ≤ q) :
    reserve n (p + 1) + n / 2 ^ q ≤ reserve n q := by
  unfold reserve
  rw [sum_range_succ (fun x ↦ n / 2 ^ x) q]
  exact Nat.add_le_add_right (sum_le_sum_of_subset (range_subset_range.mpr hpq)) _

variable {t L K : ℕ}

/-- The clock is nonincreasing up to and including the stopping index. -/
theorem Itinerary.time_le_time (I : Itinerary t L K) {i r : ℕ} (hi : i ≤ r) (hr : r ≤ I.count) :
    I.time r ≤ I.time i := by
  induction hi with
  | refl => exact le_rfl
  | @step k hik ih =>
    have hd := I.drop k (by omega)
    exact ((Nat.le_add_right _ 2).trans hd).trans (ih (by omega))

/-- Earlier active times are at least two levels above the residual time, and at most `t`. -/
theorem Itinerary.time_bounds (I : Itinerary t L K) {i r : ℕ} (hi : i < r) (hr : r ≤ I.count) :
    I.time r + 2 ≤ I.time i ∧ I.time i ≤ t := by
  constructor
  · exact (Nat.add_le_add_right (I.time_le_time (Nat.succ_le_of_lt hi) hr) 2).trans
      (I.drop i (hi.trans_le hr))
  · exact (I.time_le_time (Nat.zero_le i) (hi.le.trans hr)).trans_eq I.start

/-- The prefix of charged levels is disjoint from every level through `I.time r + 1`. -/
theorem Itinerary.reserve_add_prefix_le (I : Itinerary t L K) (n : ℕ) {r : ℕ}
    (hr0 : 0 < r) (hr : r ≤ I.count) :
    reserve n (I.time r + 1) + (∑ i ∈ range r, n / 2 ^ I.time i) ≤ reserve n t := by
  cases r with
  | zero => omega
  | succ k =>
    clear hr0
    induction k with
    | zero => simpa [I.start] using reserve_step n (I.drop 0 (by omega))
    | succ k ih =>
      have hp := ih (by omega)
      have hd := reserve_step n (I.drop (k + 1) (by omega))
      have hm := reserve_mono_time n (Nat.le_succ (I.time (k + 1)))
      calc
        _ = (reserve n (I.time (k + 1 + 1) + 1) + n / 2 ^ I.time (k + 1)) +
            (∑ i ∈ range (k + 1), n / 2 ^ I.time i) := by
              rw [sum_range_succ _ (k + 1)]
              ac_rfl
        _ ≤ _ := Nat.add_le_add_right (hd.trans hm) _
        _ ≤ _ := hp

/-- Any prefix of an itinerary can charge the reserve at most once per level. -/
theorem Itinerary.prefix_le_reserve (I : Itinerary t L K) (n : ℕ) {r : ℕ} (hr : r ≤ I.count) :
    (∑ i ∈ range r, n / 2 ^ I.time i) ≤ reserve n t := by
  by_cases h : 0 < r
  · exact (Nat.le_add_left _ _).trans (I.reserve_add_prefix_le n h hr)
  · simp [show r = 0 by omega]

/-- The residual reserve may use the size of any smaller support. -/
theorem Itinerary.reserve_add_prefix_le_of_le (I : Itinerary t L K) {m n r t' : ℕ}
    (hmn : m ≤ n) (hr0 : 0 < r) (hr : r ≤ I.count) (ht' : t' = I.time r + 1) :
    reserve m t' + (∑ i ∈ range r, n / 2 ^ I.time i) ≤ reserve n t := by
  subst t'
  exact (Nat.add_le_add_right (reserve_mono hmn _) _).trans (I.reserve_add_prefix_le n hr0 hr)

end Erdos184.EG.BackupLedger
