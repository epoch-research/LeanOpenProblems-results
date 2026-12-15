import Submission.ClockBase

/-! Choosing fresh prime moduli and designs along the logarithmic clock. -/
namespace Erdos66.Clock
open Filter Finset Real
noncomputable section

/-- Among the earlier moduli, only those of log-size at least `X` need excluding.
Each such modulus accounts for at least `X` of the elapsed clock. -/
private lemma exclusion_bound (s : Finset ℕ) (u i : ℕ) {X : ℝ} (hX : 0 < X)
    (hl : ∑ d ∈ s, log d = 10^12 * (u : ℝ) * X) :
    (s.filter fun d : ℕ ↦ X ≤ log d).card ≤ slots (prio u i) := by
  let t := s.filter fun d : ℕ ↦ X ≤ log d
  suffices h : t.card ≤ 10^12 * u from
    h.trans (Nat.mul_le_mul_left _ (Nat.le_succ_of_le (Nat.left_le_pair _ _)))
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply le_of_mul_le_mul_right _ hX
  calc
    (t.card : ℝ) * X = ∑ _ ∈ t, X := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ t, log d := sum_le_sum fun _ hd ↦ (mem_filter.mp hd).2
    _ ≤ ∑ d ∈ s, log d :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _ ↦ log_natCast_nonneg d
    _ = _ := hl

/-- Extend any prefix, imposing the growth and design requirements as soon as
its clock reaches the threshold of the current level. -/
private lemma next_entry (S : Stock) {m : ℝ → ℕ} (hm : Meter m S.H) (i : ℕ) (s : Finset ℕ) :
    ∃ (d : ℕ) (A : Design d), d.Prime ∧ 2 < d ∧ d ∉ s ∧
      let l := ∑ p ∈ s, log p
      let u := m l
      S.H u ≤ l →
        (l / (10^12 * (u : ℝ)) ≤ log d ∧ log d ≤ l / (10^8 * (u : ℝ))) ∧
        Gift S.f S.K (prio u i) d A := by
  let l := ∑ p ∈ s, log p
  let u := m l
  by_cases hl : S.H u ≤ l
  · let r := prio u i
    let X := l / (10^12 * (u : ℝ))
    have hl' : 0 < l := zero_lt_one.trans_le ((S.many u).trans hl)
    have hu : 0 < (u : ℝ) := Nat.cast_pos.mpr (hm.2.1 l)
    have hX : 0 < X := div_pos hl' (by positivity)
    have hmul : l = 10^12 * (u : ℝ) * X := (mul_div_cancel₀ l (by positivity)).symm
    have hr : r ∈ levels u := mem_biUnion.mpr ⟨u, mem_range.mpr (by omega),
      mem_image_of_mem _ (mem_range.mpr (Nat.mod_lt i (Nat.succ_pos _)))⟩
    have hfee : S.fee r ≤ X :=
      (le_div_iff₀ (by positivity)).mpr ((S.thresholds u r hr).trans hl)
    obtain ⟨d, A, hp, ho, fresh, hlo, hhi, gift⟩ :=
      S.produce r X hfee _ (exclusion_bound s u i hX hmul)
    refine ⟨d, A, hp, ho, fun h ↦ fresh (mem_filter.mpr ⟨h, hlo⟩), fun _ ↦ ⟨⟨hlo, ?_⟩, gift⟩⟩
    calc
      log d ≤ 10000 * X := hhi
      _ = l / (10^8 * (u : ℝ)) := by rw [eq_div_iff (by positivity), hmul]; ring
  · obtain ⟨n, hn⟩ := s.exists_le
    obtain ⟨d, hd, prime⟩ := Nat.exists_infinite_primes (n + 3)
    refine ⟨d, ⟨∅, fun _ ↦ 0⟩, prime, by omega, ?_, fun h ↦ (hl h).elim⟩
    exact fun h ↦ (show n < d by omega).not_ge (hn d h)

theorem make_book : MakeBook := by
  intro S m hm
  choose d A hp ho fresh good using next_entry S hm
  -- The set of previous primes is enough state for the recursion.
  let seen : ℕ → Finset ℕ :=
    Nat.rec (motive := fun _ ↦ Finset ℕ) ∅ fun i s ↦ insert (d i s) s
  let D (i : ℕ) := d i (seen i)
  have previous (i : ℕ) : seen i = (range i).image D := by
    induction i with
    | zero => simp [seen]
    | succ i ih => rw [range_add_one, image_insert, ← ih]
  have prime (i : ℕ) : (D i).Prime := hp i (seen i)
  have odd (i : ℕ) : 2 < D i := ho i (seen i)
  have inj : Function.Injective D := by
    have distinct {i j : ℕ} (h : i < j) : D i ≠ D j := by
      have hi : D i ∈ seen j := by
        rw [previous]
        exact mem_image_of_mem D (mem_range.mpr h)
      intro e
      rw [e] at hi
      exact fresh j (seen j) hi
    intro i j e
    exact le_antisymm (le_of_not_gt fun h ↦ distinct h e.symm)
      (le_of_not_gt fun h ↦ distinct h e)
  have clock_sum (i : ℕ) : clock D i = ∑ j ∈ range i, log (D j) := by
    rw [clock, Nat.cast_prod]
    exact log_prod fun j _ ↦ Nat.cast_ne_zero.mpr (prime j).ne_zero
  have elapsed (i : ℕ) : (∑ p ∈ seen i, log p) = clock D i := by
    rw [previous, sum_image inj.injOn, clock_sum]
  -- Even before the threshold is met, every slot advances the clock by at least one.
  have tend : Tendsto (clock D) atTop atTop := by
    refine tendsto_atTop_mono (f := fun i : ℕ ↦ (i : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro i
    rw [clock_sum]
    calc
      (i : ℝ) = ∑ _ ∈ range i, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ range i, log (D j) := by
        refine sum_le_sum fun j _ ↦ ?_
        have hj : (3 : ℝ) ≤ D j := by exact_mod_cast Nat.succ_le_of_lt (odd j)
        have h3 : 1 ≤ log 3 := by linarith only [log_three_gt_d9]
        exact h3.trans (log_le_log (by norm_num) hj)
  have step (i : ℕ) := good i (seen i)
  simp_rw [elapsed] at step
  obtain ⟨grow, provided⟩ := eventually_and.mp
    ((tend.eventually hm.2.2.2).mono fun i hi ↦ step i hi.1)
  let B : Book := {
    D, prime, odd, inj
    des := fun i ↦ A i (seen i)
    cap := fun i ↦ S.K (priority m D i)
    rank := priority m D
    lo := low m D
    hi := high m D
    bits := change m D
    hashes := fun a ↦ hashes S (m a) a
    pos := fun _ ↦ Nat.ceil_pos.mpr (exp_pos _) }
  exact ⟨B, ⟨⟨odd, grow⟩, rfl, rfl, rfl, rfl⟩, fun _ ↦ rfl, provided, fun _ ↦ rfl⟩

end
end Erdos66.Clock
