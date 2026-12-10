import Mathlib

/-! # Slowly changing precision clocks on exponentially sized rounds

The requirements at each level only have to be finite, not effective, monotone or uniform.
We can plan a bounded number of precision values ahead.
-/

namespace E66Slow

open Filter Finset
open scoped Topology

/-- The value of the precision clock is constant or increases by one at every step.
At most one increase occurs in any window of length `spacing`. -/
structure Clock (spacing : ℕ) where
  level : ℕ → ℕ
  mono : Monotone level
  grows : Tendsto level atTop atTop
  slow : ∀ n, level (n+spacing) ≤ level n + 1
  le_round : ∀ n, level n ≤ n

instance {s : ℕ} : CoeFun (Clock s) (fun _ ↦ ℕ → ℕ) := ⟨Clock.level⟩

lemma Clock.step {s : ℕ} (J : Clock s) (hs : 0<s) (n : ℕ) : J (n+1)=J n ∨ J (n+1)=J n+1 := by
  have h := J.mono (show n≤n+1 by omega)
  have h' := (J.mono (show n+1 ≤ n+s by omega)).trans (J.slow n)
  change J n ≤ J (n+1) at h
  change J (n+1) ≤ J n+1 at h'
  omega

lemma Clock.within {s : ℕ} (J : Clock s) {a b : ℕ} (h : b ≤ a+s) : J b ≤ J a+1 :=
  (J.mono h).trans (J.slow _)

/-- A precision threshold and its delayed inverse. -/
private def th (budget : ℕ → ℕ) (advance spacing : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => th budget advance spacing j + spacing + 1 + (range (j+advance+2)).sup budget

private lemma th_succ (b : ℕ → ℕ) (c s j : ℕ) : th b c s j+s < th b c s (j+1) := by
  rw [th]; omega

private lemma th_mono (b : ℕ → ℕ) (c s : ℕ) : StrictMono (th b c s) := by
  apply strictMono_nat_of_lt_succ; intro j; have := th_succ b c s j; omega

private lemma th_le (b : ℕ → ℕ) (c s j : ℕ) : j ≤ th b c s j :=
  (th_mono b c s).id_le j

private def inv (b : ℕ → ℕ) (c s n : ℕ) : ℕ := Nat.findGreatest (th b c s · ≤ n) n

private lemma inv_le_iff {b : ℕ → ℕ} {c s n j : ℕ} : j ≤ inv b c s n ↔ th b c s j ≤ n := by
  unfold inv
  refine ⟨fun h ↦ ((th_mono ..).monotone h).trans ?_, fun h ↦ Nat.le_findGreatest ((th_le ..).trans h) h⟩
  apply Nat.findGreatest_spec (P:=fun x ↦ th b c s x ≤ n) (m:=0) (by omega); simp [th]

private def mkClock (b : ℕ → ℕ) (c s : ℕ) : Clock s where
  level := inv b c s
  mono i j hij := inv_le_iff.mpr ((inv_le_iff.mp le_rfl).trans hij)
  grows := by rw [tendsto_atTop]; intro j; exact (eventually_ge_atTop (th b c s j)).mono fun _ h ↦ inv_le_iff.mpr h
  slow n := by
    by_contra! h
    have h₂ := inv_le_iff.mp (show inv b c s n + 1 + 1 ≤ inv b c s (n+s) by omega)
    have h₁ : ¬(th b c s (inv b c s n+1) ≤ n) := fun h ↦ (Nat.not_succ_le_self _) (inv_le_iff.mpr h)
    have h := th_succ b c s (inv b c s n+1)
    omega
  le_round n := Nat.findGreatest_le n

/-- Simultaneously satisfy all costs up to the current stage plus `advance`,
even looking `spacing` rounds ahead. -/
theorem exists_clock (cost : ℕ → ℕ) (spacing advance : ℕ) :
    ∃ J : Clock spacing, ∀ᶠ n : ℕ in atTop, ∀ i ≤ J (n+spacing)+advance, cost i ≤ n := by
  let J := mkClock cost (advance+1) spacing
  refine ⟨J, ?_⟩
  filter_upwards [J.grows.eventually_ge_atTop 1] with n hn i hi
  have hle : i ≤ J n + 1 + advance := hi.trans (Nat.add_le_add_right (J.slow n) _)
  have hth : th cost (advance+1) spacing (J n) ≤ n := inv_le_iff.mp le_rfl
  change 1 ≤ J n at hn
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show J n≠0 by omega)
  rw [hj,th] at hth
  have his : i ∈ range (j + (advance+1) + 2) := by rw [mem_range]; omega
  have h' := Finset.le_sup (f:=cost) his
  omega

/-- Two time scales. `r` is the exponent controlling tag width. `shape` (typically
controlling the power-of-two number of chunks) evolves very slowly in `r` itself.
All finite costs, including those depending jointly on both precisions, fit the clock. -/
theorem exists_nested_clock (latency slack : ℕ) (hs : 0 < latency)
    (shapeCost : ℕ → ℕ) (cost : ℕ → ℕ → ℕ) :
    ∃ (shape : Clock latency) (r : Clock latency),
      (∀ᶠ t : ℕ in atTop, ∀ i ≤ shape (t+latency)+slack, shapeCost i ≤ t) ∧
      (∀ᶠ n : ℕ in atTop, ∀ t ≤ r (n+latency)+slack, ∀ i ≤ shape t+slack, cost i t ≤ n) ∧
      Tendsto (fun n ↦ shape (r n)) atTop atTop ∧
      (∀ n, shape (r (n+1)) = shape (r n) ∨ shape (r (n+1)) = shape (r n)+1) := by
  obtain ⟨shape,hs'⟩ := exists_clock shapeCost latency slack
  let B (t : ℕ) := (range (shape t+slack+1)).sup (cost · t)
  obtain ⟨r,hr⟩ := exists_clock B latency slack
  refine ⟨shape,r,hs',?_,shape.grows.comp r.grows,?_⟩
  · filter_upwards [hr] with n hn t ht i hi
    exact (Finset.le_sup (f:=fun i ↦ cost i t) (show i ∈ range (shape t+slack+1) by simpa using hi)).trans (hn t ht)
  · intro n
    rcases r.step hs n with he|he
    · left; rw [he]
    · rw [he]; exact shape.step hs _

/-- Binary widths and numbers of chunks double on mutually exclusive subsequences. -/
theorem binary_size_calendar {s : ℕ} (J : Clock s) (hs : 0<s) (n : ℕ) :
    2^(J n) * 2^(n-J n) = 2^n ∧
      ((2^(J (n+1))=2^(J n) ∧ 2^(n+1-J (n+1))=2*(2^(n-J n))) ∨
       (2^(J (n+1))=2*(2^(J n)) ∧ 2^(n+1-J (n+1))=2^(n-J n))) := by
  have hle := J.le_round n
  change J n ≤ n at hle
  refine ⟨by rw [← pow_add]; congr 1; omega, ?_⟩
  rcases J.step hs n with h|h <;> rw [h]
  · left; rw [show n+1-J n = n-J n+1 by omega, pow_succ']; simp
  · right; rw [pow_succ', Nat.add_sub_add_right]; simp

end E66Slow
