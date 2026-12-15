import Submission.WalkTrace
import Submission.Balanced

/-!
# Removing the test functions before averaging the trace

The weights may depend on the origin modulo a number `Q` coprime to the
shift primes. The test functions can depend on the origin in *any* way.
We bound the bilinear form pointwise by a periodic function, then separate
the periodic coordinates of weights and signs by the Chinese remainder theorem.
-/
noncomputable section
namespace ET.Walk
open Finset Real Filter

variable {V : Type*} [Fintype V] [DecidableEq V]
  {P : Finset ℕ} {pos : V → ℕ} {B : ℝ} {k Q : ℕ}

omit [Fintype V] [DecidableEq V] in
lemma kernel_periodic (P : Finset ℕ) (pos : V → ℕ) (w : V → ℕ → V → ℝ) :
    Function.Periodic (kernel P pos w) (period P) := by
  intro x
  ext i j
  apply sum_congr rfl
  intro p hp
  rw [Nat.add_right_comm, periodic_of_dvd (mark_periodic p) (dvd_period hp)]

def majorant (P : Finset ℕ) (pos : V → ℕ) (B : ℝ) (k : ℕ) (μ : V → ℝ)
    (w : V → ℕ → V → ℝ) (x : ℕ) : ℝ :=
  let R := 24 * B * √(mass P)
  (∑ i, μ i) * (R + R * (Matrix.trace (kernel P pos w x ^ (2^k:ℕ)) / R ^ (2^k:ℕ)))

lemma majorant_avg (hp : ∀ p ∈ P, Nat.Prime p) (hH : 1 ≤ mass P)
    (hL : ∀ p ∈ P, 2^k ≤ p) (hB : 0 < B) {w : V → ℕ → V → ℝ} {μ : V → ℝ}
    (hr : Rows P pos w B (2^k)) (hμ : ∀ i, 0 < μ i) (hcard : Fintype.card V ≤ 2^(2^k : ℕ)) :
    avg (period P) (majorant P pos B k μ w) ≤ (∑ i, μ i) * (48*B*√(mass P)) := by
  let R := 24 * B * √(mass P)
  have hR : 0 < R := by dsimp [R]; positivity
  have ht : (avg (period P) fun x ↦ Matrix.trace (kernel P pos w x ^ (2^k:ℕ))) ≤ R^(2^k:ℕ) := by
    refine (trace_mean hp hH hL hB hr).trans ?_
    have hcard' : (Fintype.card V : ℝ) ≤ (2:ℝ)^(2^k:ℕ) := by exact_mod_cast hcard
    refine (mul_le_mul_of_nonneg_right hcard' (by positivity)).trans_eq ?_
    rw [← mul_pow, show (2:ℝ) * (12*B*√(mass P)) = R by dsimp [R]; ring]
  unfold majorant
  dsimp only
  rw [mul_avg, avg_add, avg_const (period_pos hp), mul_avg, avg_div]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun i _ ↦ (hμ i).le)
  have htr := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ ht (by positivity)) hR.le
  dsimp [R] at htr
  linarith only [htr]

/-- A uniform interval estimate for a graph with periodic auxiliary weights. -/
theorem estimate (hp : ∀ p ∈ P, Nat.Prime p) (hH : 1 ≤ mass P) (hk : 0 < k)
    (hL : ∀ p ∈ P, 2^k ≤ p) (hB : 0 < B) (hcard : Fintype.card V ≤ 2^(2^k : ℕ))
    (hQ : 0 < Q) (hcop : Nat.Coprime Q (period P))
    {μ : ℕ → V → ℝ} {w : ℕ → V → ℕ → V → ℝ}
    (hμ : ∀ x i, 0 < μ x i) (hμQ : Function.Periodic μ Q) (hwQ : Function.Periodic w Q)
    (hr : ∀ x, Rows P pos (w x) B (2^k))
    (hbal : ∀ x, Balanced (μ x) (kernel P pos (w x) x))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (a : ℕ) (f g : ℕ → V → ℝ),
      (∀ x i, |f x i| ≤ 1) → (∀ x i, |g x i| ≤ 1) →
      |avg X (fun x ↦ bil (μ (a+x)) (kernel P pos (w (a+x)) (a+x)) (f (a+x)) (g (a+x)))| ≤
        (avg Q fun x ↦ ∑ i, μ x i) * (48*B*√(mass P)) + ε := by
  let F x := majorant P pos B k (μ x) (w x)
  have h1 (y : ℕ) : Function.Periodic (fun x ↦ F x y) Q := by
    intro x
    simp only [F, hμQ x, hwQ x]
  have h2 (x : ℕ) : Function.Periodic (F x) (period P) := by
    intro y
    simp only [F, majorant, kernel_periodic P pos (w x) y]
  let G := fun x ↦ F x x
  have hper : Function.Periodic G (Q * period P) := by
    intro x
    exact (periodic_of_dvd (h1 (x + Q * period P)) (dvd_mul_right Q (period P)) x).trans
      (periodic_of_dvd (h2 x) (dvd_mul_left (period P) Q) x)
  have hmean : avg (Q * period P) G ≤ (avg Q fun x ↦ ∑ i, μ x i) * (48*B*√(mass P)) := by
    unfold G
    rw [avg_crt hQ (period_pos hp) hcop F h1 h2, ← avg_mul]
    exact avg_mono fun x _ ↦ majorant_avg hp hH hL hB (hr x) (hμ x) hcard
  filter_upwards [eventually_avg_shift (Nat.mul_pos hQ (period_pos hp)) hper hε] with X hX
  intro a f g hf hg
  refine (abs_avg_le X _).trans (le_trans (b := avg X (fun x ↦ G (a+x))) ?_ ?_)
  · refine avg_mono fun x _ ↦ ?_
    exact bil_trace _ (hμ _) _ (hbal _) k hk (by positivity) _ _ (hf _) (hg _)
  · linarith only [hmean, (abs_le.mp (hX a)).2]

end ET.Walk
