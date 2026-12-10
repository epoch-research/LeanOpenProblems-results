import Submission.FlowModel

/-!
# Decoding an integral split flow

`dot i n u f` pairs the pending masses on `[i,n)` with a node potential.
At each internal node the scalar potential equation determines the parity
of its mass, so the prescribed left-right difference gives an integral
nonnegative split. The terminal equations rule out any mass on failure.
-/

namespace SplitFlow

open Finset

private def dot (i n : ℕ) (u f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Ico i n, u j * f j

private theorem dot_head {i n : ℕ} (hi : i < n) (u f : ℕ → ℤ) :
    dot i n u f = u i * f i + dot (i+1) n u f :=
  sum_eq_sum_Ico_succ_bot hi _

private def spike (a : ℕ) (v : ℤ) (j : ℕ) : ℤ := if j = a then v else 0

private theorem spike_nonneg (a j : ℕ) {v : ℤ} (hv : 0 ≤ v) :
    0 ≤ spike a v j := by
  unfold spike
  split <;> omega

private theorem dot_spike {a i n : ℕ} (ha : a ∈ Ico i n) (v : ℤ) (f : ℕ → ℤ) :
    dot i n (spike a v) f = v * f a := by
  simp only [dot, spike, ite_mul, zero_mul, sum_ite_eq', if_pos ha]

/-- The suffix starts at the next node, so there is no need to clear the
old value at the parent: it will never be read again. -/
private def afterSplit (u : ℕ → ℤ) (a b : ℕ) (l r : ℤ) (j : ℕ) : ℤ :=
  u j + spike a l j + spike b r j

variable {g : ℕ}

private theorem dot_afterSplit (D : Program g) {i : ℕ} (hi : i < D.k)
    (u f : ℕ → ℤ) (l r : ℤ) :
    dot (i+1) (D.k+2) (afterSplit u (i+1) (D.R i) l r) f =
      dot i (D.k+2) u f - u i * f i + l * f (i+1) + r * f (D.R i) := by
  have ha : i+1 ∈ Ico (i+1) (D.k+2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hb : D.R i ∈ Ico (i+1) (D.k+2) := by
    have := D.skip i hi
    have := D.right_le i hi
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  rw [dot_head (show i < D.k+2 by omega) u f, add_sub_cancel_left]
  simp only [dot, afterSplit, spike, add_mul, ite_mul, zero_mul, sum_add_distrib,
    sum_ite_eq', if_pos ha, if_pos hb]

private theorem dvd_dot {i n : ℕ} {f : ℕ → ℤ} (u : ℕ → ℤ)
    (hf : ∀ j, i ≤ j → j < n → (2:ℤ)^i ∣ f j) : (2:ℤ)^i ∣ dot i n u f :=
  dvd_sum fun j hj => dvd_mul_of_dvd_right
    (hf j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2) _

private theorem dvd_of_odd_multiple {i j : ℕ} {v : ℤ} (hij : i ≤ j)
    (hv : ∃ z : ℤ, v = (2:ℤ)^j * (2*z+1)) : (2:ℤ)^i ∣ v := by
  obtain ⟨z, rfl⟩ := hv
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hij) _

/-- All terms of the potential equation after node `i` vanish modulo
`2^(i+1)`. Cancel `2^i` in the local term; the remaining odd factors give
an explicit integer half of `u i + e i`. -/
private theorem integral_split {D : Program g} (I : IntData D) {i : ℕ} (hi : i < D.k)
    (u e : ℕ → ℤ) (t : ℤ) (hu : 0 ≤ u i) (he : |e i| ≤ 1)
    (hp : dot i (D.k+2) u I.H + dot i D.k e I.w = (2:ℤ)^D.k * t) :
    ∃ l r : ℤ, 0 ≤ l ∧ 0 ≤ r ∧ l + r = u i ∧ l - r = e i := by
  have hH : (2:ℤ)^(i+1) ∣ dot (i+1) (D.k+2) u I.H := by
    apply dvd_dot
    intro j hij hj
    by_cases hf : j = D.k+1
    · simp [hf, I.H_fail]
    · exact dvd_of_odd_multiple hij (I.H_odd j (by omega))
  have hw : (2:ℤ)^(i+1) ∣ dot (i+1) D.k e I.w :=
    dvd_dot e fun j hij hj => dvd_of_odd_multiple hij (I.w_odd j hj)
  have ht : (2:ℤ)^(i+1) ∣ (2:ℤ)^D.k * t := dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
  have hlocal : u i * I.H i + e i * I.w i = (2:ℤ)^D.k * t -
      (dot (i+1) (D.k+2) u I.H + dot (i+1) D.k e I.w) := by
    rw [dot_head (show i < D.k+2 by omega), dot_head hi] at hp
    linear_combination hp
  obtain ⟨c, hc⟩ : (2:ℤ)^(i+1) ∣ u i * I.H i + e i * I.w i :=
    hlocal ▸ dvd_sub ht (dvd_add hH hw)
  obtain ⟨a, ha⟩ := I.H_odd i hi.le
  obtain ⟨b, hb⟩ := I.w_odd i hi
  rw [ha, hb, pow_succ] at hc
  have hprod : (2:ℤ)^i * (u i * (2*a+1) + e i * (2*b+1) - 2*c) = 0 := by
    linear_combination hc
  have hcancel := (mul_eq_zero.mp hprod).resolve_left (by positivity)
  let l := c - u i * a - e i * b
  have heven : u i + e i = 2*l := by
    dsimp [l]
    linear_combination hcancel
  obtain ⟨_, _⟩ := abs_le.mp he
  exact ⟨l, u i - l, by omega, by omega, by omega, by omega⟩

private theorem position_balance (D : Program g) {i : ℕ} (hi : i < D.k)
    {u v l r : ℤ} (hs : l + r = u) (hd : l - r = v)
    (hf : D.R i = D.k+1 → r = 0) :
    l * D.x (i+1) + r * D.x (D.R i) = u * D.x i + v * (D.x (i+1) - D.x i) := by
  rw [← hs, ← hd]
  by_cases h : D.R i = D.k+1
  · rw [hf h]; ring
  · rw [D.step_right i hi h]; ring

private theorem dot_terminal (k : ℕ) (u f : ℕ → ℤ) :
    dot k (k+2) u f = u k * f k + u (k+1) * f (k+1) := by
  rw [dot_head (show k < k+2 by omega)]
  simp only [dot, Nat.Ico_succ_singleton, sum_singleton]

private theorem dot_empty (k : ℕ) (u f : ℕ → ℤ) : dot k k u f = 0 := by
  simp [dot]

/-- Decode a suffix starting with arbitrary nonnegative pending masses.
The two scalar invariants are their total and their potential (including
unprocessed differences). In particular the current failure mass must be
zero, since subsequent splits cannot decrease it. -/
private theorem decode_suffix (D : Program g) (I : IntData D) (e : ℕ → ℤ) (t : ℤ)
    (he : ∀ j < D.k, |e j| ≤ 1) {i : ℕ} (hi : i ≤ D.k) (u : ℕ → ℤ)
    (hu : ∀ j, 0 ≤ u j) (htotal : dot i (D.k+2) u (fun _ => 1) = t)
    (hpot : dot i (D.k+2) u I.H + dot i D.k e I.w = (2:ℤ)^D.k * t) :
    u (D.k+1) = 0 ∧ (t = 0 → ∀ j, i ≤ j → j < D.k → e j = 0) ∧
    dot i (D.k+2) u D.x + dot i D.k e (fun j => D.x (j+1) - D.x j) = t*(g:ℤ) := by
  induction hi using Nat.decreasingInduction generalizing u with
  | self =>
    have hs : u D.k = t := by
      apply mul_left_cancel₀ (show (2:ℤ)^D.k ≠ 0 by positivity)
      rw [mul_comm _ (u D.k)]
      simpa only [dot_terminal, dot_empty, I.H_end, I.H_fail, mul_zero, add_zero] using hpot
    have hf : u (D.k+1) = 0 := by simpa [dot_terminal, hs] using htotal
    refine ⟨hf, fun _ j hj hj' => by omega, ?_⟩
    simp [dot_terminal, dot_empty, hs, hf, D.x_end]
  | of_succ i hi ih =>
    obtain ⟨l, r, hl, hr, hs, hd⟩ := integral_split I hi u e t (hu i) (he i hi) hpot
    let u' := afterSplit u (i+1) (D.R i) l r
    have hu' (j : ℕ) : 0 ≤ u' j :=
      add_nonneg (add_nonneg (hu j) (spike_nonneg _ j hl)) (spike_nonneg _ j hr)
    have hupdate (f : ℕ → ℤ) : dot (i+1) (D.k+2) u' f =
        dot i (D.k+2) u f - u i * f i + l * f (i+1) + r * f (D.R i) :=
      dot_afterSplit D hi u f l r
    have ht' : dot (i+1) (D.k+2) u' (fun _ => 1) = t := by
      rw [hupdate, htotal]
      simp only [mul_one]
      omega
    have hloc : l * I.H (i+1) + r * I.H (D.R i) = u i * I.H i + e i * I.w i := by
      rw [I.left_eq i hi, I.right_eq i hi, ← hs, ← hd]
      ring
    have hp' : dot (i+1) (D.k+2) u' I.H + dot (i+1) D.k e I.w = (2:ℤ)^D.k * t := by
      rw [hupdate]
      rw [dot_head hi e I.w] at hpot
      linear_combination hpot + hloc
    obtain ⟨hf', hz', hx'⟩ := ih u' hu' ht' hp'
    have hne : D.k+1 ≠ i+1 := by omega
    have hfail : u (D.k+1) + (if D.k+1 = D.R i then r else 0) = 0 := by
      simpa only [u', afterSplit, spike, if_neg hne, add_zero] using hf'
    have hnon := hu (D.k+1)
    have hf : u (D.k+1) = 0 := by split at hfail <;> omega
    have hfR (hR : D.R i = D.k+1) : r = 0 := by
      simpa only [if_pos hR.symm, hf, zero_add] using hfail
    refine ⟨hf, ?_, ?_⟩
    · intro ht0 j hij hj
      rcases hij.eq_or_lt with rfl | hij'
      · have htail : 0 ≤ dot (i+1) (D.k+2) u (fun _ => 1) :=
          sum_nonneg fun j _ => mul_nonneg (hu j) zero_le_one
        rw [dot_head (show i < D.k+2 by omega), mul_one, ht0] at htotal
        omega
      · exact hz' ht0 j hij' hj
    · have hx := position_balance D hi hs hd hfR
      rw [hupdate] at hx'
      rw [dot_head hi e (fun j => D.x (j+1) - D.x j)]
      linear_combination hx' - hx

private theorem decode_nonneg (D : Program g) (I : IntData D) (e : ℕ → ℤ) (t : ℤ)
    (he : ∀ i < D.k, |e i| ≤ 1)
    (ht : (∑ i ∈ range D.k, e i * I.w i) = ((2:ℤ)^D.k - I.H 0)*t) (hn : 0 ≤ t) :
    (t = 0 → ∀ i < D.k, e i = 0) ∧
    (∑ i ∈ range D.k, e i * (D.x (i+1) - D.x i)) = t*(g:ℤ) := by
  have h0 : 0 ∈ Ico 0 (D.k+2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hroot (f : ℕ → ℤ) : dot 0 (D.k+2) (spike 0 t) f = t * f 0 := dot_spike h0 t f
  have htotal : dot 0 (D.k+2) (spike 0 t) (fun _ => 1) = t := by rw [hroot, mul_one]
  have hpot : dot 0 (D.k+2) (spike 0 t) I.H + dot 0 D.k e I.w = (2:ℤ)^D.k * t := by
    rw [hroot, dot, ← range_eq_Ico, ht]
    ring
  obtain ⟨_, hz, hx⟩ := decode_suffix D I e t he (Nat.zero_le D.k) (spike 0 t)
    (fun j => spike_nonneg _ j hn) htotal hpot
  refine ⟨fun h i hi => hz h i (Nat.zero_le _) hi, ?_⟩
  rw [hroot, D.x_start, mul_zero, zero_add] at hx
  simpa only [dot, ← range_eq_Ico] using hx

/-- Every integral scalar relation with ternary differences has displacement
`t*g`, and at height zero there is only the zero relation. -/
theorem decode {g : ℕ} (D : Program g) (I : IntData D) (e : ℕ → ℤ) (t : ℤ)
    (he : ∀ i < D.k, |e i| ≤ 1)
    (ht : (∑ i ∈ Finset.range D.k, e i * I.w i) = ((2:ℤ)^D.k - I.H 0)*t) :
    (t = 0 → ∀ i < D.k, e i = 0) ∧
    (∑ i ∈ Finset.range D.k, e i * (D.x (i+1) - D.x i)) = t*(g:ℤ) := by
  by_cases hn : 0 ≤ t
  · exact decode_nonneg D I e t he ht hn
  · obtain ⟨_, hx⟩ := decode_nonneg D I (fun i => -e i) (-t)
      (fun i hi => by simpa only [abs_neg] using he i hi)
      (by simpa only [neg_mul, sum_neg_distrib, mul_neg] using congrArg Neg.neg ht)
      (by omega)
    refine ⟨fun ht0 => (hn (by omega)).elim, ?_⟩
    simpa only [neg_mul, sum_neg_distrib, neg_inj] using hx

end SplitFlow
