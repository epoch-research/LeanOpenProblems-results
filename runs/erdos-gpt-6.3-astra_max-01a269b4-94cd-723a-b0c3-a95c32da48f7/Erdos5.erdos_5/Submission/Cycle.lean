import Submission.Passage

/-!
# A second moment criterion using odd cycles

In a window of shifts take blocks arranged in an odd cycle. The distance between
any two shifts in neighboring blocks must be in a prescribed band. We use a positive
semidefinite lower bound for cross-block prime counts, together with an upper bound
on the number of triples, to produce two consecutive primes in the right locations.
-/

open Filter Real Finset
open scoped Topology

namespace Erdos5

/-- A nonnegative finite weighting of the possible window starts. -/
structure Sample where
  rows : Finset ℕ
  w : ℕ → ℝ
  nonneg : ∀ n ∈ rows, 0 ≤ w n

namespace Sample

variable (S : Sample)

/-- Weighted sum; no normalization is imposed on `S` itself. -/
noncomputable def avg (f : ℕ → ℝ) := ∑ n ∈ S.rows, S.w n * f n

theorem avg_mono {f g : ℕ → ℝ} (h : ∀ n ∈ S.rows, f n ≤ g n) : S.avg f ≤ S.avg g :=
  sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h n hn) (S.nonneg _ hn)

/-- Weighted correlation of two observables. -/
noncomputable def corr (f g : ℕ → ℝ) := S.avg (fun n => f n * g n)

private lemma cycle_sq (v : ℕ → ℝ) {r : ℕ} (hr : Odd r) (hper : v r = v 0) :
    4 * (v 0) ^ 2 ≤ (r : ℝ) * ∑ i ∈ range r, (v i + v (i+1)) ^ 2 := by
  let u (i : ℕ) := (-1 : ℝ) ^ i * v i
  have hsub (i : ℕ) : (u i - u (i+1)) ^ 2 = (v i + v (i+1)) ^ 2 := by
    have he : u i - u (i+1) = (-1 : ℝ) ^ i * (v i + v (i+1)) := by
      dsimp only [u]
      rw [pow_succ]
      ring
    rw [he, mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
    simp
  have hsum := sum_mul_sq_le_sq_mul_sq (range r) (fun _ => (1 : ℝ))
    (fun i => u i - u (i+1))
  simp only [one_mul, one_pow, hsub, sum_range_sub', sum_const, card_range, nsmul_eq_mul,
    mul_one] at hsum
  have he : u 0 - u r = 2 * v 0 := by
    dsimp only [u]
    rw [pow_zero, hr.neg_one_pow, hper]
    ring
  rw [he, mul_pow] at hsum
  norm_num at hsum
  exact hsum

private lemma cycle_corr (u : ℕ → ℕ → ℝ) {r : ℕ} (hr : Odd r) (hper : u r = u 0) :
    4 * S.corr (u 0) (u 0) ≤ (r : ℝ) * ∑ i ∈ range r,
      S.avg (fun n => (u i n + u (i+1) n) ^ 2) := by
  unfold corr avg
  rw [Finset.mul_sum, Finset.sum_comm (s := range r), Finset.mul_sum]
  refine sum_le_sum (fun n hn => ?_)
  rw [← mul_sum]
  have he := mul_le_mul_of_nonneg_left
    (cycle_sq (fun i => u i n) hr (congrFun hper n)) (S.nonneg n hn)
  convert he using 1 <;> ring

private lemma sq_avg (a : ℝ) (v w : ℕ → ℝ) :
    S.avg (fun n => (a * v n + w n) ^ 2) =
      a^2 * S.corr v v + 2 * a * S.corr v w + S.corr w w := by
  unfold corr avg
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A Gram matrix with diagonal at most `1+δ` cannot have all cross entries
along an odd cycle at most `-1+2δ`, where `δ` can be taken of order `r⁻²`. -/
theorem cycle (u : ℕ → ℕ → ℝ) {r : ℕ} {δ : ℝ} (hr : Odd r) (hper : u r = u 0)
    (hδ : (2 * (r : ℝ)^2 + 3) * δ < 1)
    (hnorm : ∀ i, i ≤ r → S.corr (u i) (u i) ≤ 1 + δ) :
    ∃ i < r, -1 + 2 * δ < S.corr (u i) (u (i+1)) := by
  by_contra! hbad
  have hedge (i : ℕ) (hi : i < r) : S.avg (fun n => (u i n + u (i+1) n)^2) ≤ 6 * δ := by
    have he := S.sq_avg 1 (u i) (u (i+1))
    norm_num at he
    rw [he]
    linarith [hnorm i hi.le, hnorm (i+1) hi, hbad i hi]
  have htop : 4 * S.corr (u 0) (u 0) ≤ (r : ℝ) * (r * (6 * δ)) := by
    refine (S.cycle_corr u hr hper).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r))
    simpa only [card_range, nsmul_eq_mul] using
      (sum_le_card_nsmul (range r) (fun i => S.avg (fun n => (u i n + u (i+1) n)^2))
        (6 * δ) (fun i hi => hedge i (mem_range.mp hi)))
  have hbot : 0 ≤ S.avg (fun n => (2 * u 0 n + u 1 n)^2) :=
    sum_nonneg fun n hn => mul_nonneg (S.nonneg n hn) (sq_nonneg _)
  rw [S.sq_avg] at hbot
  linarith [hnorm 1 hr.pos, hbad 0 hr.pos]

end Sample

/-- Prime count on a translate of a set of shifts. -/
def blockCount (A : Finset ℕ) (n : ℕ) : ℕ :=
  (A.filter fun h => (n + h).Prime).card

/-- If a window contains two particular primes and no third prime, these two
are consecutive. -/
private theorem pair_of_window {C ε X : ℝ} {n L a b : ℕ} (hx : X ≤ n)
    (ht : ((n + L : ℕ) : ℝ) ≤ 3 * X) (ha : a ≤ L) (hb : b ≤ L) (hab : a < b)
    (hp : (n+a).Prime) (hq : (n+b).Prime)
    (hh : |(Nat.dist a b : ℝ) / log X - C| < ε)
    (hcount : blockCount (Icc 0 L) n ≤ 2) : AtScale C ε X := by
  have hcon : Consecutive (n+a) (n+b) := by
    refine ⟨hp, hq, by omega, ?_⟩
    intro r hpr hrq hprime
    have he : n + (r - n) = r := by omega
    apply (not_lt.mpr hcount)
    apply Finset.two_lt_card_iff.mpr
    refine ⟨a, b, r-n, ?_, ?_, ?_, by omega, by omega, by omega⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, ha⟩, hp⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hb⟩, hq⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, he.symm ▸ hprime⟩
  refine ⟨n+a, n+b, hcon, hx.trans (Nat.cast_le.mpr (by omega)),
    le_trans (Nat.cast_le.mpr (by omega)) ht, ?_⟩
  rw [Nat.dist_eq_sub_of_le hab.le, Nat.cast_sub hab.le] at hh
  rw [Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub]
  exact hh

/-- Quantitative hypotheses for a window of length `L` at scale `X`.

`A i` are the shift blocks, indexed in cyclic order. `μ i` are reference
masses. `u i` are centered observables that serve as proxies for the normalized
prime counts. For the first `r` blocks the second moments should be bounded
as in `norm`, and a mixed moment comparison is needed only along cycle edges.
`triples` is an upper bound for the contribution of all additional primes.
-/
structure CycleEstimate (C ε X : ℝ) where
  L : ℕ
  S : Sample
  r : ℕ
  odd : Odd r
  δ : ℝ
  small : (2 * (r : ℝ)^2 + 3) * δ < 1
  A : ℕ → Finset ℕ
  μ : ℕ → ℝ
  u : ℕ → ℕ → ℝ
  cyclic : u r = u 0
  scale : ∀ n ∈ S.rows, X ≤ n ∧ ((n + L : ℕ) : ℝ) ≤ 3 * X
  inside : ∀ i ≤ r, ∀ a ∈ A i, a ≤ L
  band : ∀ i < r, ∀ a ∈ A i, ∀ b ∈ A (i+1),
    a ≠ b ∧ |(Nat.dist a b : ℝ) / log X - C| < ε
  pos : ∀ i ≤ r, 0 < μ i
  norm : ∀ i ≤ r, S.corr (u i) (u i) ≤ 1 + δ
  pairs : ∀ i < r, μ i * μ (i+1) * (1 + S.corr (u i) (u (i+1)) - δ) ≤
    S.avg (fun n => (blockCount (A i) n : ℝ) * (blockCount (A (i+1)) n : ℝ))
  triples : ∀ i < r, S.avg (fun n =>
      (blockCount (A i) n : ℝ) * (blockCount (A (i+1)) n : ℝ) *
        ((blockCount (Icc 0 L) n - 2 : ℕ) : ℝ)) ≤ μ i * μ (i+1) * δ

/-- Extraction of a pair, without dropping the condition of consecutiveness. -/
theorem CycleEstimate.atScale {C ε X : ℝ} (E : CycleEstimate C ε X) : AtScale C ε X := by
  obtain ⟨i, hi, hcorr⟩ := E.S.cycle E.u E.odd E.cyclic E.small E.norm
  have hpair := E.pairs i hi
  have htriple := E.triples i hi
  have hm := mul_pos (E.pos i hi.le) (E.pos (i+1) hi)
  have hlt := mul_lt_mul_of_pos_left
    (show E.δ < 1 + E.S.corr (E.u i) (E.u (i+1)) - E.δ by linarith) hm
  by_contra hno
  refine (not_le.mpr ((htriple.trans_lt hlt).trans_le hpair)) (E.S.avg_mono ?_)
  intro n hn
  by_cases h : 2 < blockCount (Icc 0 E.L) n
  · have h1 : (1 : ℝ) ≤ ((blockCount (Icc 0 E.L) n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ blockCount (Icc 0 E.L) n - 2 by omega)
    exact le_mul_of_one_le_right (by positivity) h1
  by_cases ha : blockCount (E.A i) n = 0
  · simp [ha]
  by_cases hb : blockCount (E.A (i+1)) n = 0
  · simp [hb]
  obtain ⟨a, ha'⟩ := card_pos.mp (Nat.pos_of_ne_zero ha)
  obtain ⟨b, hb'⟩ := card_pos.mp (Nat.pos_of_ne_zero hb)
  obtain ⟨haA, hp⟩ := mem_filter.mp ha'
  obtain ⟨hbA, hq⟩ := mem_filter.mp hb'
  have haL := E.inside i hi.le a haA
  have hbL := E.inside (i+1) hi b hbA
  obtain ⟨hne, hband⟩ := E.band i hi a haA b hbA
  obtain ⟨hx, ht⟩ := E.scale n hn
  exfalso
  apply hno
  rcases hne.lt_or_gt with hab | hba
  · exact pair_of_window hx ht haL hbL hab hp hq hband (le_of_not_gt h)
  · rw [Nat.dist_comm] at hband
    exact pair_of_window hx ht hbL haL hba hq hp hband (le_of_not_gt h)

/-- Reduction of the limit-point problem to finite moment estimates. -/
theorem gap_limits_of_cycles
    (est : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ X : ℝ, N ≤ X ∧ Nonempty (CycleEstimate c ε X))
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => (primeGap (n i) : ℝ) / log (n i)) atTop (𝓝 C) := by
  apply gap_limits_of_approximations _ C hC
  intro c hc ε hε N
  obtain ⟨X, hX, ⟨E⟩⟩ := est c hc ε hε N
  exact ⟨X, hX, E.atScale⟩

end Erdos5
