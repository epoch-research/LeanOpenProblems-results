import Submission.Tilt
import Submission.PrimePrefix
import Submission.TauBounds

/-!
# A majorant by small divisors

Suppose `m ≤ X^k`. Take a prefix `a` of its prime factorization such that
`a ≤ X < a * p`, with `p` the next prime factor. The suffix has at most
`O_k(exp (k*j))` divisors, for `j` essentially `log X / log p`, truncated at
a small multiple of `log X`. At least one member of every complementary pair
of divisors of `a` has the large tilt `d^s`, with `s log X = 2(k+1)j`.
This gives a pointwise divisor bound using a summable mixture of the tilts.
-/

noncomputable section
open Finset Polynomial Real
open scoped ArithmeticFunction.sigma

namespace Erdos975

private def param (k : ℕ) : ℝ := 2 * ((k : ℝ) + 1)
private def levels (A : ℝ) (X : ℕ) : Finset ℕ := Iic ⌊log X / (2 * A)⌋₊
private def slope (A : ℝ) (X j : ℕ) : ℝ := A * j / log X

def divWeight (k X d : ℕ) : ℝ :=
  ∑ j ∈ levels (param k) X, exp (-j : ℝ) * tilt (slope (param k) X j) (param k) d

lemma divWeight_nonneg (k X d : ℕ) : 0 ≤ divWeight k X d :=
  sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (tilt_nonneg ..)

private lemma tilt_pair {a : ℕ} {A s : ℝ} (hs : 0 ≤ s)
    (hap : ∀ q ∈ a.primeFactors, s * log q ≤ A) :
    (σ 0 a : ℝ) * exp (s * log a / 2) ≤ 2 * ∑ d ∈ a.divisors, tilt s A d := by
  rw [two_mul, ← Nat.sum_div_divisors a (tilt s A)]
  conv_rhs => lhs; rw [Nat.sum_div_divisors]
  rw [← sum_add_distrib, ArithmeticFunction.sigma_zero_apply, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hdv,ha⟩ := Nat.mem_divisors.mp hd
  have h₁ : 0 < d := Nat.pos_of_mem_divisors hd
  have h₂ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hdv) h₁
  have he : log (a : ℝ) = log d + log (↑(a / d : ℕ) : ℝ) := by
    rw [← log_mul (by positivity) (by positivity), ← Nat.cast_mul, Nat.mul_div_cancel' hdv]
  rw [tilt, tilt, if_pos (fun q hq => hap q (Nat.primeFactors_mono hdv ha hq)),
    if_pos (fun q hq => hap q (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdv) ha hq)), he]
  rcases le_total (log (d : ℝ)) (log (↑(a / d : ℕ) : ℝ)) with h|h
  · refine le_trans ?_ (le_add_of_nonneg_left (exp_nonneg _))
    rw [exp_le_exp]; nlinarith
  · refine le_trans ?_ (le_add_of_nonneg_right (exp_nonneg _))
    rw [exp_le_exp]; nlinarith

private lemma slope_level {X : ℕ} (hX : 1 < X) {A : ℝ} (hA : 0 < A) (p : ℕ) :
    ∃ j ∈ levels A X, log X / max (2 * A) (log p) ≤ (j : ℝ) + 1 ∧
      slope A X j * log p ≤ A := by
  have h := log_pos (show (1 : ℝ) < X by exact_mod_cast hX)
  let M := max (2 * A) (log p)
  have hM : 2 * A ≤ M := le_max_left _ _
  have hM' : 0 < M := lt_of_lt_of_le (by positivity) hM
  let j := ⌊log X / M⌋₊
  refine ⟨j, mem_Iic.mpr (Nat.floor_mono (div_le_div_of_nonneg_left h.le (by positivity) hM)),
    (Nat.lt_floor_add_one _).le, ?_⟩
  have h₁ := (le_div_iff₀ hM').mp (Nat.floor_le (div_nonneg h.le hM'.le))
  rw [slope, div_mul_eq_mul_div, div_le_iff₀ h, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (le_max_right _ _) (Nat.cast_nonneg j)).trans h₁) hA.le

private lemma compensate {a p X j k : ℕ} (ha : 0 < a) (hp : 0 < p) (hX : 1 < X)
    (hstop : X < a * p) (hjp : slope (param k) X j * log p ≤ param k) :
    exp (k * ((j : ℝ) + 1)) ≤ exp (2 * k + 1) * exp (-j : ℝ) *
      exp (slope (param k) X j * log a / 2) := by
  have h := log_pos (show (1 : ℝ) < X by exact_mod_cast hX)
  have h₁ := log_le_log (show 0 < (X : ℝ) by exact_mod_cast Nat.zero_lt_of_lt hX) (Nat.cast_le.mpr hstop.le)
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at h₁
  have hs : 0 ≤ slope (param k) X j := by unfold slope param; positivity
  have h₂ := mul_le_mul_of_nonneg_left h₁ hs
  have he : slope (param k) X j * log X = param k * j := div_mul_cancel₀ _ h.ne'
  rw [he, mul_add] at h₂
  rw [← exp_add, ← exp_add, exp_le_exp]
  unfold param at *
  linarith

theorem divisor_majorant (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m X : ℕ, 1 < X → m ≤ X ^ k →
      (σ 0 m : ℝ) ≤ C * ∑ d ∈ m.divisors with d ≤ X, divWeight k X d := by
  have hA : 0 < param k := by unfold param; positivity
  obtain ⟨B,hB,hτ⟩ := tau_rough_bound (show 0 < 2 * param k by positivity)
  have hB₀ : 0 < B := lt_of_lt_of_le zero_lt_one hB
  refine ⟨2 * B * exp (2 * k + 1), by positivity, fun m X hX hmX => ?_⟩
  rcases m.eq_zero_or_pos with rfl|hm
  · simp
  obtain ⟨a,b,p,he,haX,hstop,hap,hbp⟩ := prime_prefix (by omega : 0 < X) hm
  have ha := Nat.pos_of_mul_pos_right (he ▸ hm : 0 < a * b)
  have hb := Nat.pos_of_mul_pos_left (he ▸ hm : 0 < a * b)
  have hp := Nat.pos_of_mul_pos_left (Nat.zero_le X |>.trans_lt hstop)
  obtain ⟨j,hj,hjl,hjp⟩ := slope_level hX hA p
  have hX₁ := log_pos (show (1 : ℝ) < X by exact_mod_cast hX)
  let s := slope (param k) X j
  have hs : 0 ≤ s := by unfold s slope; positivity
  have ht := tilt_pair (a := a) hs (A := param k) (fun q hq =>
    (mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr
      (Nat.prime_of_mem_primeFactors hq).pos) (Nat.cast_le.mpr (hap q hq))) hs).trans hjp)
  have hlogb : log (b : ℝ) ≤ k * log X := by
    rw [← log_pow, ← Nat.cast_pow]
    apply log_le_log (Nat.cast_pos.mpr hb)
    exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left b ha).trans (he ▸ hmX))
  have hE : exp (log b / max (2 * param k) (log p)) ≤ exp (k * ((j : ℝ) + 1)) := by
    rw [exp_le_exp]
    refine (div_le_div_of_nonneg_right hlogb (by positivity)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hjl (Nat.cast_nonneg k)
  have hbτ := (hτ b p hb hbp).trans (mul_le_mul_of_nonneg_left
    (hE.trans (compensate ha hp hX hstop hjp)) hB₀.le)
  have hsub : a.divisors ⊆ {d ∈ m.divisors | d ≤ X} := by
    intro d hd
    exact mem_filter.mpr ⟨Nat.divisors_subset_of_dvd hm.ne' ⟨b,he⟩ hd,
      (Nat.le_of_dvd ha (Nat.mem_divisors.mp hd).1).trans haX⟩
  calc
    _ ≤ (σ 0 a : ℝ) * σ 0 b := by rw [he]; exact_mod_cast tau_submul a b
    _ ≤ _ := by
      refine le_trans (mul_le_mul_of_nonneg_left hbτ (Nat.cast_nonneg _)) ?_
      calc
        _ = (B * exp (2 * k + 1) * exp (-j : ℝ)) * ((σ 0 a : ℝ) * exp (s * log a / 2)) := by
          dsimp only [s]; ring
        _ ≤ _ := by
          refine le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
          rw [show ∀ T : ℝ, B * exp (2 * k + 1) * exp (-j : ℝ) * (2 * T) =
            2 * B * exp (2 * k + 1) * (exp (-j : ℝ) * T) by intro T; ring, mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => divWeight_nonneg ..))
          refine sum_le_sum fun d _ => ?_
          unfold divWeight
          exact single_le_sum (f := fun i : ℕ => exp (-i : ℝ) * tilt (slope (param k) X i) (param k) d) (fun _ _ =>
            mul_nonneg (exp_nonneg _) (tilt_nonneg ..)) hj

lemma divWeight_mean (f : ℤ[X]) (hd : f.natDegree ≠ 0) (hi : Irreducible f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 < X →
      ∑ d ∈ Icc 1 X, divWeight k X d * ((rho f d : ℝ) / d) ≤ C * logRoots f X := by
  have hA : 0 < param k := by unfold param; positivity
  obtain ⟨C,hC,ht⟩ := tilt_bound f hd hi hA.le
  refine ⟨(∑' j : ℕ, exp (-j : ℝ)) * C, mul_nonneg
    (tsum_nonneg fun _ => exp_nonneg _) hC.le, fun X hX => ?_⟩
  have hX₁ := log_pos (show (1 : ℝ) < X by exact_mod_cast hX)
  have h₁ : 0 ≤ logRoots f X := by unfold logRoots; positivity
  simp only [divWeight, sum_mul]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (summable_exp_neg_nat.sum_le_tsum (levels (param k) X) (fun _ _ => exp_nonneg _)) hC.le) h₁)
  rw [mul_assoc, sum_mul]
  refine sum_le_sum fun j hj => ?_
  simp only [mul_assoc, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (ht _ (by unfold slope; positivity) ?_ _) (exp_nonneg _)
  have h := (Nat.cast_le.mpr (mem_Iic.mp hj) : (j : ℝ) ≤ ⌊log X / (2 * param k)⌋₊)
  have h' := (le_div_iff₀ (show 0 < 2 * param k by positivity)).mp
    (h.trans (Nat.floor_le (by positivity)))
  rw [slope, ← mul_div_assoc, div_le_iff₀ hX₁]; linarith

/-- The majorizing weights are uniformly integrable for the logarithmic
root weight. A fixed finite number of levels has bounded weights, and the
remaining exponential tail has arbitrarily small mean. -/
lemma divWeight_tight (f : ℤ[X]) (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ∀ S ⊆ Icc 1 N,
      ∑ d ∈ S, divWeight k N d * ((rho f d : ℝ) / d) ≤
        C * ∑ d ∈ S, (rho f d : ℝ) / d + ε * logRoots f N := by
  let A := param k
  have hA : 0 < A := by unfold A param; positivity
  obtain ⟨B,hB,h⟩ := tilt_bound f hd hi hA.le
  let w (j : ℕ) := exp (-j : ℝ)
  have hsum : Summable w := summable_exp_neg_nat
  obtain ⟨J,hJ⟩ := (hsum.hasSum.tendsto_sum_nat.eventually_const_le
    (sub_lt_self _ (div_pos hε hB))).exists
  refine ⟨1 + ∑ j ∈ range J, w j * exp (A*j), by unfold w; positivity, ?_⟩
  intro N hN S hS
  let R (d : ℕ) : ℝ := (rho f d : ℝ) / d
  have hR (d : ℕ) : 0 ≤ R d := by unfold R; positivity
  have hN' := log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  let T := levels A N
  let F (j : ℕ) := w j * ∑ d ∈ S, tilt (slope A N j) A d * R d
  have he : (∑ d ∈ S, divWeight k N d * R d) = ∑ j ∈ T, F j := by
    simp only [divWeight, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [F, T, A, w, mul_sum]
  change (∑ d ∈ S, divWeight k N d * R d) ≤ _
  rw [he, ← sum_inter_add_sum_sdiff T (range J)]
  apply add_le_add
  · change (∑ j ∈ T ∩ range J, F j) ≤ _ * ∑ d ∈ S, R d
    have h₀ : 0 ≤ ∑ d ∈ S, R d := sum_nonneg (fun _ _ => hR _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)) h₀)
    rw [sum_mul]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (inter_subset_right ..)
      (fun j _ _ => show 0 ≤ F j from mul_nonneg (exp_nonneg _) (sum_nonneg (fun _ _ =>
        mul_nonneg (tilt_nonneg ..) (hR _)))))
    apply sum_le_sum
    intro j _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
    rw [mul_sum]
    refine sum_le_sum fun d hsd => mul_le_mul_of_nonneg_right ?_ (hR _)
    unfold tilt
    split_ifs
    · rw [exp_le_exp]
      have hlog := log_le_log (Nat.cast_pos.mpr (mem_Icc.mp (hS hsd)).1)
        (Nat.cast_le.mpr (mem_Icc.mp (hS hsd)).2)
      rw [slope, div_mul_eq_mul_div, div_le_iff₀ hN']
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    · exact exp_nonneg _
  · have hw : ∑ j ∈ T \ range J, w j ≤ ε / B := by
      have hsub : T \ range J ⊆ (T ∪ range J) \ range J :=
        sdiff_subset_sdiff (subset_union_left ..) (Subset.refl _)
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => exp_nonneg _)).trans ?_
      have hu := hsum.sum_le_tsum (T ∪ range J) (fun _ _ => exp_nonneg _)
      rw [← sum_sdiff (subset_union_right (s₁ := T) (s₂ := range J))] at hu
      linarith
    have hr : 0 ≤ logRoots f N := by unfold logRoots; positivity
    calc
      _ ≤ ∑ j ∈ T \ range J, w j * (B * logRoots f N) := by
        apply sum_le_sum
        intro j hj
        have hle := (Nat.cast_le.mpr (mem_Iic.mp (mem_sdiff.mp hj).1) :
          (j : ℝ) ≤ ⌊log N / (2 * A)⌋₊)
        have h' := (le_div_iff₀ (show 0 < 2 * A by positivity)).mp
          (hle.trans (Nat.floor_le (by positivity)))
        have hs : 2 * slope A N j ≤ 1 := by
          rw [slope, ← mul_div_assoc, div_le_iff₀ hN']; linarith
        apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
        exact (sum_le_sum_of_subset_of_nonneg hS
          (fun _ _ _ => mul_nonneg (tilt_nonneg ..) (hR _))).trans
          (h _ (by unfold slope; positivity) hs N)
      _ ≤ _ := by
        rw [← sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hB).mp hw) hr

end Erdos975
