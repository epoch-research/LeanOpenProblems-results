import FormalConjecturesUtil

/-!
# Binomial Identities and Quasiconvexity Bounds for Erdős Problem 1020

This file proves the elementary `ℕ` binomial identities and inequalities needed in the proof of the
Erdős Matching Conjecture (Erdős Problem 1020):

1. Binomial ratio monotonicity (`choose_pred_mul_le`) and Pascal telescoping
   (`choose_add_eq_add_sum`).
2. The quasiconvexity bound (`quasiconvex_choose_bound`):
   for $1 \le r$, $1 \le q \le s$, and $(s + 1)r - 1 \le n$,
   $$\binom{n}{r} - \binom{n - q}{r} + \binom{(s - q + 1)r - 1}{r}
     \le \max\left(\binom{(s + 1)r - 1}{r}, \binom{n}{r} - \binom{n - s}{r}\right).$$
3. Vandermonde convolution on `Finset.range` / `Finset.Ico` and the star-vs-clique comparison at
   $M = (s + 1)r - 1$:
   $$\binom{M - 1 - s}{r - 1} \le \binom{M - 1}{r - 1} - \binom{M - 1 - s}{r - 1}.$$
-/

namespace Erdos1020

/-
## Basic binomial telescoping and ratio monotonicity
-/

/-- Telescoping Pascal's identity: for $1 \le r$,
$\binom{m + t}{r} = \binom{m}{r} + \sum_{j=0}^{t-1} \binom{m + j}{r - 1}$. -/
theorem choose_add_eq_add_sum {m r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    (m + t).choose r = m.choose r + ∑ j ∈ Finset.range t, (m + j).choose (r - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hr' : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
    calc
      (m + (t + 1)).choose r = ((m + t) + 1).choose ((r - 1) + 1) := by
        rw [← Nat.add_assoc, ← hr']
      _ = (m + t).choose (r - 1) + (m + t).choose r := by
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hr']
      _ = m.choose r + (∑ j ∈ Finset.range t, (m + j).choose (r - 1) +
            (m + t).choose (r - 1)) := by
        rw [ih]
        omega
      _ = m.choose r + ∑ j ∈ Finset.range (t + 1), (m + j).choose (r - 1) := by
        rw [Finset.sum_range_succ]

/-- Difference form of Pascal telescoping for $1 \le r$. -/
theorem choose_add_sub_choose_eq_sum {m r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    (m + t).choose r - m.choose r = ∑ j ∈ Finset.range t, (m + j).choose (r - 1) := by
  rw [choose_add_eq_add_sum hr t, Nat.add_sub_cancel_left]

/-- Elementary `ℕ` binomial ratio monotonicity: for $1 \le a \le b$,
$\binom{b}{k} \binom{a - 1}{k} \le \binom{b - 1}{k} \binom{a}{k}$. -/
theorem choose_pred_mul_le (k a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    b.choose k * (a - 1).choose k ≤ (b - 1).choose k * a.choose k := by
  rcases le_or_gt a k with hak | hka
  · have hzero : (a - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero]
  · have hb1 : (b - 1) + 1 = b := by omega
    have ha1 : (a - 1) + 1 = a := by omega
    have hIdB : (b - 1).choose k * b = b.choose k * (b - k) := by
      simpa [hb1] using Nat.choose_mul_succ_eq (b - 1) k
    have hIdA : (a - 1).choose k * a = a.choose k * (a - k) := by
      simpa [ha1] using Nat.choose_mul_succ_eq (a - 1) k
    have hPos : 0 < (b - k) * a := Nat.mul_pos (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_right _ hPos
    have hFactor : b * (a - k) ≤ (b - k) * a := by
      rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm k a]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right k hab) (b * a)
    calc
      (b.choose k * (a - 1).choose k) * ((b - k) * a)
        = (b.choose k * (b - k)) * ((a - 1).choose k * a) := by ring
      _ = ((b - 1).choose k * b) * (a.choose k * (a - k)) := by rw [← hIdB, ← hIdA]
      _ = ((b - 1).choose k * a.choose k) * (b * (a - k)) := by ring
      _ ≤ ((b - 1).choose k * a.choose k) * ((b - k) * a) :=
        Nat.mul_le_mul_left _ hFactor

/-
## Quasiconvexity bound for Reduction 1
-/

/-- The auxiliary function $h(x) = \binom{n}{r} - \binom{n - x}{r} + \binom{(s - x + 1)r - 1}{r}$
for $0 \le x \le s$. -/
def quasiconvexAux (r s n x : ℕ) : ℕ :=
  n.choose r - (n - x).choose r + ((s - x + 1) * r - 1).choose r

private def stepA (r n x : ℕ) : ℕ :=
  (n - 1 - x).choose (r - 1)

private def stepB (r s x : ℕ) : ℕ :=
  ((s - x + 1) * r - 1).choose r - ((s - x) * r - 1).choose r

lemma quasiconvexAux_zero (r s n : ℕ) :
    quasiconvexAux r s n 0 = ((s + 1) * r - 1).choose r := by
  simp [quasiconvexAux]

lemma quasiconvexAux_self {r : ℕ} (hr : 1 ≤ r) (s n : ℕ) :
    quasiconvexAux r s n s = n.choose r - (n - s).choose r := by
  have hlt : r - 1 < r := by omega
  simp [quasiconvexAux, Nat.choose_eq_zero_of_lt hlt]

private lemma stepA_pos {r s n x : ℕ} (hr : 1 ≤ r) (hn : (s + 1) * r - 1 ≤ n) (hxs : x < s) :
    0 < stepA r n x := by
  apply Nat.choose_pos
  have h1 : 2 * r ≤ (s - x + 1) * r := Nat.mul_le_mul_right r (by omega)
  have h2 : x ≤ x * r := Nat.le_mul_of_pos_right x hr
  have h3 : (s - x + 1) * r + x * r = (s + 1) * r := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

private lemma quasiconvexAux_step {r s n x : ℕ} (hr : 1 ≤ r) (hn : (s + 1) * r - 1 ≤ n)
    (hxs : x < s) :
    quasiconvexAux r s n x + stepA r n x = quasiconvexAux r s n (x + 1) + stepB r s x := by
  have h1 : 2 * r ≤ (s - x + 1) * r := Nat.mul_le_mul_right r (by omega)
  have h2 : x ≤ x * r := Nat.le_mul_of_pos_right x hr
  have h3 : (s - x + 1) * r + x * r = (s + 1) * r := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hxn : x + 1 ≤ n := by omega
  have hr' : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  have hnx : (n - 1 - x) + 1 = n - x := by omega
  have hnx1 : n - (x + 1) = n - 1 - x := by omega
  have hPascal : (n - x).choose r = stepA r n x + (n - (x + 1)).choose r := by
    rw [← hnx, ← hr', Nat.choose_succ_succ, Nat.succ_eq_add_one, hr', hnx1, stepA]
  have hChooseLe : (n - x).choose r ≤ n.choose r := Nat.choose_le_choose r (by omega)
  have hSubEq : s - (x + 1) + 1 = s - x := by omega
  have hBLe : ((s - x) * r - 1).choose r ≤ ((s - x + 1) * r - 1).choose r :=
    Nat.choose_le_choose r (Nat.sub_le_sub_right (Nat.mul_le_mul_right r (by omega)) 1)
  unfold quasiconvexAux stepB
  rw [hSubEq]
  omega

private lemma stepB_eq_sum {r s x : ℕ} (hr : 1 ≤ r) (hxs : x < s) :
    stepB r s x = ∑ j ∈ Finset.range r, ((s - x) * r - 1 + j).choose (r - 1) := by
  have hpos : 1 ≤ (s - x) * r := Nat.mul_pos (by omega) hr
  have hAdd : (s - x + 1) * r - 1 = ((s - x) * r - 1) + r := by
    rw [Nat.add_mul, one_mul]
    omega
  unfold stepB
  rw [hAdd, choose_add_sub_choose_eq_sum hr r]

private lemma stepA_mul_stepB_succ_le {r s n x : ℕ} (hr : 1 ≤ r) (hn : (s + 1) * r - 1 ≤ n)
    (hxs : x + 1 < s) :
    stepA r n x * stepB r s (x + 1) ≤ stepA r n (x + 1) * stepB r s x := by
  rw [stepB_eq_sum hr hxs, stepB_eq_sum hr (by omega), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hjr : j < r := Finset.mem_range.mp hj
  let u := (s - x) * r - 1 + j
  let v := (s - (x + 1)) * r - 1 + j
  have hpos1 : 1 ≤ (s - (x + 1)) * r := Nat.mul_pos (by omega) hr
  have hpos2 : 2 * r ≤ (s - x) * r := Nat.mul_le_mul_right r (by omega)
  have hu1 : 1 ≤ u := by omega
  have hvu : v ≤ u - 1 := by
    have hsplit : (s - x) * r = (s - (x + 1)) * r + r := by
      have hsub : s - x = (s - (x + 1)) + 1 := by omega
      rw [hsub, Nat.add_mul, one_mul]
    omega
  have hun : u ≤ n - 1 - x := by
    have h1 : (s - x + 1) * r = (s - x) * r + r := by rw [Nat.add_mul, one_mul]
    have h2 : x ≤ x * r := Nat.le_mul_of_pos_right x hr
    have h3 : (s - x + 1) * r + x * r = (s + 1) * r := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  have hStepA1 : stepA r n (x + 1) = (n - 1 - x - 1).choose (r - 1) := rfl
  calc
    stepA r n x * v.choose (r - 1)
      ≤ stepA r n x * (u - 1).choose (r - 1) :=
        Nat.mul_le_mul_left _ (Nat.choose_le_choose (r - 1) hvu)
    _ ≤ (n - 1 - x - 1).choose (r - 1) * u.choose (r - 1) :=
        choose_pred_mul_le (r - 1) u (n - 1 - x) hu1 hun
    _ = stepA r n (x + 1) * u.choose (r - 1) := by rw [← hStepA1]

private lemma quasiconvexAux_mono_step {r s n x : ℕ} (hr : 1 ≤ r) (hn : (s + 1) * r - 1 ≤ n)
    (hxs : x + 1 < s) (hle : quasiconvexAux r s n x ≤ quasiconvexAux r s n (x + 1)) :
    quasiconvexAux r s n (x + 1) ≤ quasiconvexAux r s n (x + 2) := by
  have hEq1 := quasiconvexAux_step hr hn (by omega : x < s)
  have hEq2 := quasiconvexAux_step hr hn hxs
  change quasiconvexAux r s n (x + 1) + stepA r n (x + 1) =
    quasiconvexAux r s n (x + 2) + stepB r s (x + 1) at hEq2
  have hBA : stepB r s x ≤ stepA r n x := by omega
  have hCross := stepA_mul_stepB_succ_le hr hn hxs
  have hMul : stepA r n x * stepB r s (x + 1) ≤ stepA r n x * stepA r n (x + 1) := by
    calc
      stepA r n x * stepB r s (x + 1) ≤ stepA r n (x + 1) * stepB r s x := hCross
      _ ≤ stepA r n (x + 1) * stepA r n x := Nat.mul_le_mul_left _ hBA
      _ = stepA r n x * stepA r n (x + 1) := Nat.mul_comm _ _
  have hBA2 : stepB r s (x + 1) ≤ stepA r n (x + 1) :=
    Nat.le_of_mul_le_mul_left hMul (stepA_pos hr hn (by omega))
  omega

private lemma quasiconvexAux_le_self_of_step {r s n : ℕ} (hr : 1 ≤ r) (hn : (s + 1) * r - 1 ≤ n) :
    ∀ t x : ℕ, s - (x + 1) = t → x < s →
      quasiconvexAux r s n x ≤ quasiconvexAux r s n (x + 1) →
      quasiconvexAux r s n (x + 1) ≤ quasiconvexAux r s n s
  | 0, x, ht, hxs, _ => by
    have hEq : x + 1 = s := by omega
    rw [hEq]
  | t + 1, x, ht, _, hle => by
    have hxs' : x + 1 < s := by omega
    have hNext := quasiconvexAux_mono_step hr hn hxs' hle
    have hIH := quasiconvexAux_le_self_of_step hr hn t (x + 1) (by omega) hxs' hNext
    exact hNext.trans hIH

/-- Quasiconvexity bound on $h(q)$ for all $0 \le q \le s$. -/
theorem quasiconvex_choose_bound_of_le {r s n q : ℕ} (hr : 1 ≤ r) (hqs : q ≤ s)
    (hn : (s + 1) * r - 1 ≤ n) :
    n.choose r - (n - q).choose r + ((s - q + 1) * r - 1).choose r ≤
      max (((s + 1) * r - 1).choose r) (n.choose r - (n - s).choose r) := by
  rw [← quasiconvexAux_zero r s n, ← quasiconvexAux_self hr s n]
  change quasiconvexAux r s n q ≤ max (quasiconvexAux r s n 0) (quasiconvexAux r s n s)
  induction q with
  | zero => exact le_max_left _ _
  | succ q ih =>
    rcases le_total (quasiconvexAux r s n (q + 1)) (quasiconvexAux r s n q) with hdec | hinc
    · exact hdec.trans (ih (by omega))
    · have hToEnd := quasiconvexAux_le_self_of_step hr hn (s - (q + 1)) q rfl (by omega) hinc
      exact hToEnd.trans (le_max_right _ _)

/-- Quasiconvexity bound for Reduction 1: for $1 \le r$, $1 \le q \le s$, and
$(s + 1)r - 1 \le n$,
$\binom{n}{r} - \binom{n - q}{r} + \binom{(s - q + 1)r - 1}{r}
  \le \max\left(\binom{(s + 1)r - 1}{r}, \binom{n}{r} - \binom{n - s}{r}\right)$. -/
theorem quasiconvex_choose_bound {r s n q : ℕ} (hr : 1 ≤ r) (_hq : 1 ≤ q) (hqs : q ≤ s)
    (hn : (s + 1) * r - 1 ≤ n) :
    n.choose r - (n - q).choose r + ((s - q + 1) * r - 1).choose r ≤
      max (((s + 1) * r - 1).choose r) (n.choose r - (n - s).choose r) :=
  quasiconvex_choose_bound_of_le hr hqs hn

/-- `k`-indexed restatement of `quasiconvex_choose_bound` (with $k = s + 1$). -/
theorem quasiconvex_choose_bound_k {r k n q : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hqk : q ≤ k - 1)
    (hn : r * k - 1 ≤ n) :
    n.choose r - (n - q).choose r + (r * (k - q) - 1).choose r ≤
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  have hk1 : (k - 1) + 1 = k := by omega
  have hkq : (k - 1 - q + 1) * r = r * (k - q) := by
    rw [Nat.mul_comm]
    congr 1
    omega
  have hn' : ((k - 1) + 1) * r - 1 ≤ n := by
    rw [hk1, Nat.mul_comm]
    exact hn
  have hMain := quasiconvex_choose_bound_of_le hr hqk hn'
  rw [hkq, hk1, Nat.mul_comm k r] at hMain
  have hkn : k - 1 ≤ n := by
    have h1 : 1 * k ≤ r * k := Nat.mul_le_mul_right k hr
    omega
  rcases eq_or_lt_of_le hkn with hEq | hLt
  · have hr1 : r = 1 := by
      by_contra hne
      have h2 : 2 * k ≤ r * k := Nat.mul_le_mul_right k (by omega)
      omega
    subst hr1
    simp only [one_mul, Nat.choose_one_right] at hMain ⊢
    omega
  · have hsub' : n - (k - 1) = n - k + 1 := by omega
    rwa [hsub'] at hMain

/-
## Vandermonde convolution and Star-vs-Clique helper at `(M - 1, r - 1, s)`
-/

/-- `Finset.range` form of Vandermonde's convolution identity. -/
theorem vandermonde_range (a b k : ℕ) :
    (a + b).choose k = ∑ i ∈ Finset.range (k + 1), a.choose i * b.choose (k - i) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Splitting off the $i = 0$ term in Vandermonde's identity gives the exact expansion of
$\binom{m}{k} - \binom{m - s}{k}$ for $s \le m$. -/
theorem choose_sub_choose_eq_vandermonde_Ico {m s k : ℕ} (hsm : s ≤ m) :
    m.choose k - (m - s).choose k =
      ∑ i ∈ Finset.Ico 1 (k + 1), s.choose i * (m - s).choose (k - i) := by
  have hm : s + (m - s) = m := Nat.add_sub_of_le hsm
  have hVand := vandermonde_range s (m - s) k
  rw [hm] at hVand
  have hSplit : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hSplit, Finset.sum_insert (by simp)] at hVand
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero] at hVand
  omega

/-- Exact identity at $M = (s + 1)r - 1$ for $2 \le r$ and $1 \le s$:
$s \binom{M - 1 - s}{r - 2} = \binom{M - 1 - s}{r - 1}$. -/
theorem mul_choose_sub_two_eq_choose_sub_one {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) :
    s * (((s + 1) * r - 1) - 1 - s).choose (r - 2) =
      (((s + 1) * r - 1) - 1 - s).choose (r - 1) := by
  let a := ((s + 1) * r - 1) - 1 - s
  have hr1 : (r - 2) + 1 = r - 1 := by omega
  have hId := Nat.choose_succ_right_eq a (r - 2)
  rw [hr1] at hId
  have hDiff : a - (r - 2) = s * (r - 1) := by
    have hsr : 2 * s ≤ s * r := by
      calc
        2 * s = s * 2 := Nat.mul_comm 2 s
        _ ≤ s * r := Nat.mul_le_mul_left s hr
    have hmul1 : (s + 1) * r = s * r + r := Nat.succ_mul s r
    have hmul2 : s * (r - 1) = s * r - s := Nat.mul_sub_one s r
    dsimp [a]
    omega
  have hMulEq : (s * a.choose (r - 2)) * (r - 1) = a.choose (r - 1) * (r - 1) := by
    calc
      (s * a.choose (r - 2)) * (r - 1) = a.choose (r - 2) * (s * (r - 1)) := by ring
      _ = a.choose (r - 2) * (a - (r - 2)) := by rw [← hDiff]
      _ = a.choose (r - 1) * (r - 1) := hId.symm
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) hMulEq

/-- At $M = (s + 1)r - 1$ with $2 \le r$ and $1 \le s$,
$2 \binom{M - 1 - s}{r - 1} \le \binom{M - 1}{r - 1}$. -/
theorem two_mul_choose_le_choose {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) :
    2 * (((s + 1) * r - 1) - 1 - s).choose (r - 1) ≤
      (((s + 1) * r - 1) - 1).choose (r - 1) := by
  let M := (s + 1) * r - 1
  let a := M - 1 - s
  have hAdd : a + s = M - 1 := by
    have hsr : 2 * s ≤ s * r := by
      calc
        2 * s = s * 2 := Nat.mul_comm 2 s
        _ ≤ s * r := Nat.mul_le_mul_left s hr
    have hmul1 : (s + 1) * r = s * r + r := Nat.succ_mul s r
    dsimp [a, M]
    omega
  have hTel := choose_add_eq_add_sum (m := a) (r := r - 1) (by omega) s
  have hr2 : (r - 1) - 1 = r - 2 := by omega
  rw [hAdd, hr2] at hTel
  have hSumLower : s * a.choose (r - 2) ≤ ∑ j ∈ Finset.range s, (a + j).choose (r - 2) := by
    calc
      s * a.choose (r - 2) = ∑ _j ∈ Finset.range s, a.choose (r - 2) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range s, (a + j).choose (r - 2) :=
        Finset.sum_le_sum (fun j _ ↦ Nat.choose_le_choose (r - 2) (Nat.le_add_right a j))
  have hId := mul_choose_sub_two_eq_choose_sub_one hr hs
  change s * a.choose (r - 2) = a.choose (r - 1) at hId
  change 2 * a.choose (r - 1) ≤ (M - 1).choose (r - 1)
  omega

/-- Star-vs-Clique comparison at $M = (s + 1)r - 1$ for $3 \le r$ and $1 \le s$:
$\binom{M - 1 - s}{r - 1} \le \binom{M - 1}{r - 1} - \binom{M - 1 - s}{r - 1}$. -/
theorem choose_le_choose_sub_choose {r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s) :
    (((s + 1) * r - 1) - 1 - s).choose (r - 1) ≤
      (((s + 1) * r - 1) - 1).choose (r - 1) -
        (((s + 1) * r - 1) - 1 - s).choose (r - 1) := by
  have h := two_mul_choose_le_choose (by omega : 2 ≤ r) hs
  omega

/-- Named-`M` version of `choose_le_choose_sub_choose` for convenient `apply` / `rw` usage. -/
theorem choose_le_choose_sub_choose_of_eq {r s M : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s)
    (hM : M = (s + 1) * r - 1) :
    (M - 1 - s).choose (r - 1) ≤ (M - 1).choose (r - 1) - (M - 1 - s).choose (r - 1) := by
  subst hM
  exact choose_le_choose_sub_choose hr hs

/-- Strict Star-vs-Clique comparison at $M = (s + 1)r - 1$ when $3 \le r$ and $2 \le s$. -/
theorem choose_lt_choose_sub_choose {r s : ℕ} (hr : 3 ≤ r) (hs : 2 ≤ s) :
    (((s + 1) * r - 1) - 1 - s).choose (r - 1) <
      (((s + 1) * r - 1) - 1).choose (r - 1) -
        (((s + 1) * r - 1) - 1 - s).choose (r - 1) := by
  let M := (s + 1) * r - 1
  let a := M - 1 - s
  have hsm : s ≤ M - 1 := by
    have hsr : 3 * s ≤ s * r := by
      calc
        3 * s = s * 3 := Nat.mul_comm 3 s
        _ ≤ s * r := Nat.mul_le_mul_left s hr
    have hmul1 : (s + 1) * r = s * r + r := Nat.succ_mul s r
    dsimp [M]
    omega
  have hVand := choose_sub_choose_eq_vandermonde_Ico (k := r - 1) hsm
  have hr1 : (r - 1) + 1 = r := by omega
  rw [hr1] at hVand
  have hSub : ({1, 2} : Finset ℕ) ⊆ Finset.Ico 1 r := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_Ico]
    omega
  have hTwoTerms : s.choose 1 * a.choose (r - 1 - 1) + s.choose 2 * a.choose (r - 1 - 2) ≤
      ∑ i ∈ Finset.Ico 1 r, s.choose i * a.choose (r - 1 - i) := by
    calc
      s.choose 1 * a.choose (r - 1 - 1) + s.choose 2 * a.choose (r - 1 - 2)
        = ∑ i ∈ ({1, 2} : Finset ℕ), s.choose i * a.choose (r - 1 - i) := by simp
      _ ≤ ∑ i ∈ Finset.Ico 1 r, s.choose i * a.choose (r - 1 - i) :=
        Finset.sum_le_sum_of_subset hSub
  have hr2 : r - 1 - 1 = r - 2 := by omega
  have hr3 : r - 1 - 2 = r - 3 := by omega
  rw [hr2, hr3, Nat.choose_one_right] at hTwoTerms
  have hId := mul_choose_sub_two_eq_choose_sub_one (by omega : 2 ≤ r) (by omega : 1 ≤ s)
  change s * a.choose (r - 2) = a.choose (r - 1) at hId
  have hPos : 0 < s.choose 2 * a.choose (r - 3) := by
    apply Nat.mul_pos (Nat.choose_pos hs)
    apply Nat.choose_pos
    have hsr : 3 * s ≤ s * r := by
      calc
        3 * s = s * 3 := Nat.mul_comm 3 s
        _ ≤ s * r := Nat.mul_le_mul_left s hr
    have hmul1 : (s + 1) * r = s * r + r := Nat.succ_mul s r
    dsimp [a, M]
    omega
  dsimp only [a, M] at hVand hTwoTerms hId hPos ⊢
  omega

end Erdos1020
