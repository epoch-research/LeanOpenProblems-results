import Submission.Interface

/-! A deterministic serialization of a finite symmetric random walk. -/

namespace E1

namespace Sawtooth

/- A phase runs around a circle of length `4B`, starting at phase `B`.
The position of the corresponding walk is the piecewise linear triangular
wave with range `[-B,B]`. -/
def phase (B i : ℕ) := (i+B) % (4*B)
def pos (B i : ℕ) : ℤ :=
  let u := phase B i
  if u ≤ 2*B then (u : ℤ) - B else 3*(B : ℤ) - u
def step (B i : ℕ) : ℤ := if phase B i < 2*B then 1 else -1

def endpt (B i : ℕ) := phase B i = 0 ∨ phase B i = 2*B
instance (B i : ℕ) : Decidable (endpt B i) := inferInstanceAs (Decidable (_ ∨ _))

def alt (B n i : ℕ) : ℕ :=
  if endpt B i then n + 1 else min (i + (4*B-1)) n

lemma phase_lt {B : ℕ} (hB : 0 < B) (i : ℕ) : phase B i < 4*B :=
  Nat.mod_lt _ (by omega)

lemma phase_succ {B : ℕ} (hB : 0 < B) (i : ℕ) :
    phase B (i+1) = if phase B i + 1 < 4*B then phase B i + 1 else 0 := by
  have ht := phase_lt hB i
  change (i+1+B) % (4*B) = _
  rw [show i+1+B=i+B+1 by omega, Nat.add_mod]
  have h1 : 1 % (4*B) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1]; change (phase B i + 1) % (4*B) = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show phase B i + 1 = 4*B by omega, Nat.mod_self]

lemma phase_back {B : ℕ} (hB : 0 < B) {i : ℕ} (hi : 0 < phase B i) :
    phase B (i+(4*B-1)) = phase B i - 1 := by
  have ht := phase_lt hB i
  change (i+(4*B-1)+B) % (4*B) = _
  rw [show i+(4*B-1)+B=(i+B)+(4*B-1) by omega, Nat.add_mod,
    Nat.mod_eq_of_lt (show 4*B-1 < 4*B by omega)]
  change (phase B i +(4*B-1)) % (4*B) = _
  rw [show phase B i + (4*B-1) = phase B i-1 + 4*B by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma phase_last {B : ℕ} (hB : 0 < B) (K : ℕ) : phase B (K * (4*B) + B) = 2*B := by
  unfold phase
  rw [show K*(4*B)+B+B=2*B+K*(4*B) by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

lemma pos_start {B : ℕ} (hB : 0 < B) : pos B 0 = 0 := by
  have hh : phase B 0 = B := by unfold phase; simp [Nat.mod_eq_of_lt (show B < 4*B by omega)]
  simp [pos, hh, show B ≤ 2*B by omega]

lemma pos_succ {B : ℕ} (hB : 0 < B) (i : ℕ) : pos B (i+1) = pos B i + step B i := by
  have ht := phase_lt hB i
  simp only [pos, step, phase_succ hB]
  split_ifs <;> omega

lemma pos_back {B : ℕ} (hB : 0 < B) {i : ℕ} (hi : ¬ endpt B i) :
    pos B (i+(4*B-1)) = pos B i - step B i := by
  have ht := phase_lt hB i
  simp only [endpt, not_or] at hi
  simp only [pos, step, phase_back hB (by omega : 0 < phase B i)]
  split_ifs <;> omega

lemma pos_bound {B : ℕ} (hB : 0 < B) (i : ℕ) : |pos B i| ≤ B := by
  have ht := phase_lt hB i
  rw [abs_le]; simp only [pos]; split_ifs <;> omega

lemma step_bound (B i : ℕ) : |step B i| ≤ 1 := by
  unfold step; split <;> norm_num

lemma step_sq (B i : ℕ) : (step B i : ℚ)^2 = 1 := by
  unfold step; split <;> norm_num

lemma pos_endpoint {B : ℕ} (hB : 0 < B) {i : ℕ} (hi : endpt B i) :
    |pos B i - step B i| = (B : ℤ) + 1 := by
  rcases hi with hi | hi
  · simp [pos, step, hi, show 0 < 2*B by omega, abs_of_nonpos (show -(B : ℤ) - 1 ≤ 0 by omega), add_comm]
  · simp [pos, step, hi]
    rw [abs_of_nonneg (by omega)]; omega

/- Backwards evaluation of a finite branching program, with terminal labels
`1` (index `n`, rejection) and `0` (any larger index, acceptance). -/
def prob (n : ℕ) (a : ℕ → ℕ) (ha : ∀ i < n, i < a i) (i : ℕ) : ℚ :=
  if hi : i < n then (prob n a ha (i+1) + prob n a ha (a i)) / 2
  else if i = n then 1 else 0
termination_by n-i
decreasing_by
  all_goals have := ha i hi; omega

lemma prob_rec {n : ℕ} {a : ℕ → ℕ} {ha : ∀ i < n, i < a i} {i : ℕ} (hi : i < n) :
    2 * prob n a ha i = prob n a ha (i+1) + prob n a ha (a i) := by
  rw [prob, dif_pos hi]; ring

lemma prob_last {n : ℕ} {a : ℕ → ℕ} {ha : ∀ i < n, i < a i} : prob n a ha n = 1 := by
  rw [prob, dif_neg (by omega), if_pos rfl]

lemma prob_after {n : ℕ} {a : ℕ → ℕ} {ha : ∀ i < n, i < a i} {i : ℕ} (hi : n < i) : prob n a ha i = 0 := by
  rw [prob, dif_neg (by omega), if_neg (by omega)]


/- `pot` pays for the remaining expected time: at each step the mean of
its two new values is exactly the old value minus one. -/
def pot (B : ℕ) (z : ℤ) : ℚ := ((B : ℚ) + 1)^2 - (z : ℚ)^2

lemma pot_nonneg {B : ℕ} {z : ℤ} (h : |z| ≤ (B:ℤ)+1) : 0 ≤ pot B z := by
  have hh := abs_le.mp h
  have h1 : 0 ≤ (B : ℚ)+1-z := by exact_mod_cast (show 0 ≤ (B:ℤ)+1-z by omega)
  have h2 : 0 ≤ (B : ℚ)+1+z := by exact_mod_cast (show 0 ≤ (B:ℤ)+1+z by omega)
  unfold pot; nlinarith [mul_nonneg h1 h2]

lemma pot_children {B : ℕ} (hB : 0 < B) (i : ℕ) :
    0 ≤ pot B (pos B i + step B i) ∧ 0 ≤ pot B (pos B i - step B i) := by
  have h1 := abs_le.mp (pos_bound hB i)
  have h2 := abs_le.mp (step_bound B i)
  constructor <;> apply pot_nonneg <;> rw [abs_le] <;> omega

lemma pot_add (B i : ℕ) :
    pot B (pos B i + step B i) + pot B (pos B i - step B i) = 2 * pot B (pos B i) - 2 := by
  simp only [pot, step]; split_ifs <;> push_cast <;> ring

lemma alt_bounds {B K : ℕ} (hB : 0 < B) (i : ℕ) (hi : i < K*(4*B)+B+1) :
    i+1 < alt B (K*(4*B)+B+1) i ∧ alt B (K*(4*B)+B+1) i ≤ K*(4*B)+B+1+1 := by
  unfold alt; split_ifs with h
  · omega
  · have hne : i ≠ K*(4*B)+B := by
      rintro rfl
      exact h (Or.inr (phase_last hB K))
    omega

lemma sup_bound {B n : ℕ} (hB : 0 < B) (ha : ∀ i < n, i < alt B n i)
    (i : ℕ) (hi : i < n) :
    prob n (alt B n) ha i * n ≤ (i:ℚ) + (4*B:ℚ) * pot B (pos B i) := by
  suffices hs : ∀ k i : ℕ, n-i ≤ k → i<n →
      prob n (alt B n) ha i * n ≤ (i:ℚ) + (4*B:ℚ)*pot B (pos B i) from hs (n-i) i le_rfl hi
  intro k
  induction k with
  | zero => intro i hlo hin; omega
  | succ k ih =>
    intro i hlo hin
    have hpri0 := (pot_children hB i).1
    have halt0 := (pot_children hB i).2
    have hfour : (0:ℚ) ≤ 4*B := by positivity
    have hjump (j : ℕ) (y : ℤ) (hi' : i < j) (hj : j ≤ i+4*B) (hn' : j ≤ n)
        (hs : j<n → pos B j = y) (hy : 0 ≤ pot B y) :
        prob n (alt B n) ha j * n ≤ (i:ℚ) + 4*B + (4*B:ℚ) * pot B y := by
      have hjq : (j:ℚ) ≤ (i:ℚ) + 4*B := by exact_mod_cast hj
      rcases lt_or_eq_of_le hn' with hlt | rfl
      · have h := ih j (by omega) hlt
        rw [hs hlt] at h
        linarith only [h, hjq]
      · rw [prob_last, one_mul]
        linarith only [hjq, mul_nonneg hfour hy]
    have hp : prob n (alt B n) ha (i+1) * n ≤
        (i:ℚ)+4*B+(4*B:ℚ)*pot B (pos B i + step B i) :=
      hjump (i+1) _ (by omega) (by omega) (by omega) (fun _ => pos_succ hB i) hpri0
    have hs : prob n (alt B n) ha (alt B n i) * n ≤
        (i:ℚ)+4*B+(4*B:ℚ)*pot B (pos B i - step B i) := by
      by_cases he : endpt B i
      · rw [alt, if_pos he, prob_after (by omega), zero_mul]
        positivity
      · have hh : alt B n i = min (i+(4*B-1)) n := by rw [alt, if_neg he]
        apply hjump _ _ (ha i hin) (by rw [hh]; omega) (by rw [hh]; omega) _ halt0
        intro hlt; rw [hh] at hlt ⊢
        rw [min_eq_left (by omega)]; exact pos_back hB he
    have hr := congrArg (fun z : ℚ => z * n) (prob_rec (ha := ha) hin)
    have ht := congrArg (fun z : ℚ => (4*B:ℚ)*z) (pot_add B i)
    -- Both identities simplify by beta reduction in the linear calculation.
    linarith only [hp, hs, hr, ht]

end Sawtooth
open Sawtooth

theorem graph_exists (H : ℕ) : Nonempty (Graph H) := by
  let B := H+1
  have hB : 0 < B := by dsimp [B]; omega
  let K := 4 * (B+1)^2
  let n := K * (4*B) + B + 1
  have hn : 0<n := by dsimp [n]; omega
  have hbnds : ∀i<n, i+1 < alt B n i ∧ alt B n i ≤ n+1 := alt_bounds hB
  have ha : ∀i<n, i < alt B n i := fun i h => by have := (hbnds i h).1; omega
  refine ⟨{
    n := n, hn := hn, alt := alt B n, h_alt := hbnds,
    lvl := pos B, h := step B, start := pos_start hB, small := fun i _ => step_bound B i,
    pri := fun i _ => pos_succ hB i, side := ?_, good := ?_,
    q := prob n (alt B n) ha, q_rej := prob_last, q_acc := prob_after (by omega),
    recur := fun _ hi => prob_rec hi, q0 := ?_ }⟩
  · intro i hi has
    by_cases he : endpt B i
    · rw [alt, if_pos he] at has; omega
    · rw [alt, if_neg he] at has ⊢
      rw [min_eq_left (by omega)]; exact pos_back hB he
  · intro i hi has
    by_cases he : endpt B i
    · rw [pos_endpoint hB he]; dsimp [B]; omega
    · rw [alt, if_neg he] at has; omega
  · have bound := sup_bound hB ha 0 hn
    rw [pos_start hB, pot] at bound
    simp only [Int.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero, Nat.cast_zero, zero_add] at bound
    have hnq : (0:ℚ) < n := by exact_mod_cast hn
    apply (le_div_iff₀ (by norm_num : (0:ℚ)<4)).2
    have he : (n:ℚ) = (4*((B:ℚ)+1)^2)*(4*B) + B + 1 := by
      dsimp [n,K]; push_cast; ring
    apply (mul_le_mul_iff_of_pos_right hnq).mp
    nlinarith only [bound, he, Nat.cast_nonneg (α:=ℚ) B, mul_nonneg (by positivity : (0:ℚ) ≤ (4*B:ℚ)) (sq_nonneg ((B:ℚ)+1))]

end E1
