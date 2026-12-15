import Submission.LargeSieve

/-!
# Lower bounds for sieve mass on small squarefree integers

We first compare the two sums of prime weights `log p / p` and `1 / p`, by
tracking the logarithm of a partial sum. This gives a lower bound on an
Euler product. Bounding its first logarithmic moment gives the same lower
bound up to a constant when the product is cut off at a power of the
largest prime allowed.
-/

namespace Erdos431
open Finset Real
noncomputable section

theorem prime_weight_upper {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ n.primesLE, log p / p ≤ log n + log 4 := by
  have h : (range n).Nonempty := card_pos.mp (by simpa using hn)
  calc
    _ ≤ ∑ p ∈ n.primesLE, log p / #(residues (range n) p) := by
      refine sum_le_sum fun p hp ↦ ?_
      have : NeZero p := ⟨(Nat.prime_of_mem_primesLE hp).ne_zero⟩
      refine div_le_div_of_nonneg_left (log_natCast_nonneg p)
        (Nat.cast_pos.mpr (residues_pos h p)) ?_
      exact_mod_cast (card_le_univ (residues (range n) p)).trans (ZMod.card p).le
    _ ≤ _ := by
      simpa [card_range, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0)]
        using larger_sieve hn (range n) h (fun _ hi ↦ (mem_range.mp hi).le) n

private def accum (n : ℕ) : ℝ := 4 + ∑ p ∈ n.primesLE, log p / p

private theorem accum_pos (n : ℕ) : 0 < accum n := by
  refine add_pos_of_pos_of_nonneg (by norm_num) (sum_nonneg fun p _ ↦ ?_)
  exact div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem log_accum (n : ℕ) :
    log (accum n) ≤ log 4 + ∑ p ∈ n.primesLE, 1 / (p : ℝ) := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    have hprev := accum_pos n
    have hthis := accum_pos (n+1)
    unfold accum at *
    rw [Nat.primesLE_succ] at hthis ⊢
    split_ifs at hthis ⊢ with hp
    · have hn : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
      rw [sum_insert hn, add_left_comm, add_comm (log _ / _)] at hthis
      rw [sum_insert hn, add_left_comm, add_comm (log _ / _), sum_insert hn]
      let a := accum n
      let p := n + 1
      have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have h : log p ≤ a := by
        have hw := prime_weight_lower hp.pos
        rw [Nat.primesLE_succ, if_pos hp, sum_insert hn] at hw
        have hs : log p / p ≤ 1 := (div_le_one hp').mpr (log_le_self hp'.le)
        unfold a accum p at *
        linarith only [hw, hs]
      change log (a + log p / p) ≤ _
      change 0 < a + log p / p at hthis
      change 0 < a at hprev
      have hl : log (a + log p / p) - log a ≤ 1 / p := by
        rw [← log_div hthis.ne' hprev.ne']
        apply le_trans (log_le_sub_one_of_pos (div_pos hthis hprev))
        change (a + log p / p) / a - 1 ≤ 1 / p
        have ha : 0 < a := hprev
        field_simp
        linarith only [h]
      change log a ≤ _ at ih
      unfold p at hl ⊢
      linarith only [ih, hl]
    · exact ih

/-- Quantitative divergence of the sum of the reciprocals of the primes. -/
theorem prime_harmonic {n : ℕ} (hn : 1 < n) :
    log (log n) ≤ log 4 + ∑ p ∈ n.primesLE, 1 / (p : ℝ) := by
  refine (log_le_log (log_pos (by exact_mod_cast hn)) ?_).trans (log_accum n)
  unfold accum
  linarith [prime_weight_lower (Nat.zero_lt_of_lt hn)]

/-- Upper bound for a first moment over the subsets of a finite set. -/
theorem powerset_moment (P : Finset ℕ) (w f : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hf : ∀ p ∈ P, 0 ≤ f p) :
    ∑ D ∈ P.powerset, (∏ p ∈ D, w p) * (∑ p ∈ D, f p) ≤
      (∏ p ∈ P, (1 + w p)) * (∑ p ∈ P, w p * f p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha ih =>
    have hwa := hw a (mem_insert_self _ _)
    have hfa := hf a (mem_insert_self _ _)
    have hw' : ∀ p ∈ P, 0 ≤ w p := fun p hp ↦ hw p (mem_insert_of_mem hp)
    have ih' := ih hw' (fun p hp ↦ hf p (mem_insert_of_mem hp))
    let E := ∏ p ∈ P, (1 + w p)
    let S := ∑ p ∈ P, w p * f p
    let T := ∑ D ∈ P.powerset, (∏ p ∈ D, w p) * (∑ p ∈ D, f p)
    have he : 0 ≤ E := prod_nonneg fun p hp ↦ add_nonneg zero_le_one (hw' p hp)
    have h (D : Finset ℕ) (hD : D ∈ P.powerset) :
        (∏ p ∈ insert a D, w p) * (∑ p ∈ insert a D, f p) =
        w a * f a * (∏ p ∈ D, w p) + w a * ((∏ p ∈ D, w p) * (∑ p ∈ D, f p)) := by
      have hn : a ∉ D := fun h ↦ ha (mem_powerset.mp hD h)
      rw [prod_insert hn, sum_insert hn]; ring
    rw [sum_powerset_insert ha, sum_congr rfl h, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← prod_one_add, prod_insert ha, sum_insert ha]
    change T + (w a * f a * E + w a * T) ≤ (1 + w a) * E * (w a * f a + S)
    change T ≤ E * S at ih'
    linarith only [mul_le_mul_of_nonneg_left ih' (show 0 ≤ 1 + w a by positivity),
      show 0 ≤ w a ^ 2 * (f a * E) by positivity]

/-- Prime packets past `r` with product at most `q`. -/
def denominators (r z q : ℕ) :=
  ((z.primesLE \ r.primesLE).powerset.filter fun D ↦ (∏ p ∈ D, p) ≤ q)

def eulerMass (r z : ℕ) : ℝ :=
  ∏ p ∈ z.primesLE \ r.primesLE, (1 + 32 / (p : ℝ))

private theorem eulerMass_lower {r z : ℕ} (hr : 32 ≤ r) (hz : r ≤ z) :
    (log z)^16 ≤ exp (16 * (log 4 + ∑ p ∈ r.primesLE, 1 / (p:ℝ))) * eulerMass r z := by
  have hl : 0 < log z := log_pos (by exact_mod_cast (by omega : 1 < z))
  have he : 0 < eulerMass r z := prod_pos fun p _ ↦ by positivity
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_mul (by positivity) he.ne', log_exp, eulerMass,
    log_prod (fun p _ ↦ by positivity)]
  have hh := prime_harmonic (show 1 < z by omega)
  rw [← sum_sdiff (show r.primesLE ⊆ z.primesLE from Nat.primesLE_mono hz)] at hh
  have h : 16 * (∑ p ∈ z.primesLE \ r.primesLE, 1 / (p:ℝ)) ≤
      ∑ p ∈ z.primesLE \ r.primesLE, log (1 + 32 / (p:ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    have hp' := Nat.prime_of_mem_primesLE h1
    have hpr : r < p := lt_of_not_ge fun h ↦ h2 (Nat.mem_primesLE.mpr ⟨h,hp'⟩)
    have hp32 : (32:ℝ) < p := by exact_mod_cast hr.trans_lt hpr
    have hpos : 0 < (p:ℝ) := by linarith
    apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + 32 / (p:ℝ)))
    field_simp
    linarith
  push_cast
  linarith only [hh,h]

private theorem eulerMass_tail {r z : ℕ} (hz : 4 ≤ z) :
    eulerMass r z ≤ 2 * ∑ D ∈ denominators r z (z^128), ∏ p ∈ D, 32 / (p : ℝ) := by
  let P := z.primesLE \ r.primesLE
  let w (p : ℕ) := 32 / (p : ℝ)
  have hw (p : ℕ) : 0 ≤ w p := by unfold w; positivity
  have hz' : 0 < z := by omega
  have hl : 0 < log z := log_pos (by exact_mod_cast (by omega : 1 < z))
  have hu : ∑ p ∈ P, w p * log p ≤ 64 * log z := by
    calc
      _ ≤ ∑ p ∈ z.primesLE, 32 * (log p / p) := by
        refine le_trans (b := ∑ p ∈ z.primesLE, w p * log p) ?_ ?_
        · refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ ↦ ?_
          exact mul_nonneg (hw p) (log_natCast_nonneg _)
        exact le_of_eq (sum_congr rfl fun _ _ ↦ by unfold w; ring)
      _ ≤ _ := by
        rw [← mul_sum]
        linarith [prime_weight_upper hz', log_le_log (by norm_num) (show (4:ℝ) ≤ z by exact_mod_cast hz)]
  have he : 0 < eulerMass r z := prod_pos fun p _ ↦ by positivity
  have hm := (powerset_moment P w (fun p ↦ log p) (fun p _ ↦ hw p)
    (fun p _ ↦ log_natCast_nonneg p)).trans (mul_le_mul_of_nonneg_left hu he.le)
  have hsmall (D : Finset ℕ) (hD : D ∈ P.powerset) :
      (∏ p ∈ D, w p) * (128 * log z) ≤
        (if (∏ p ∈ D, p) ≤ z^128 then (∏ p ∈ D, w p) else 0) * (128 * log z) +
          (∏ p ∈ D, w p) * ∑ p ∈ D, log p := by
    have hn : 0 ≤ ∏ p ∈ D, w p := prod_nonneg fun p _ ↦ hw p
    split_ifs with hd
    · exact le_add_of_nonneg_right (mul_nonneg hn (sum_nonneg fun p _ ↦ log_natCast_nonneg p))
    rw [zero_mul, zero_add]
    apply mul_le_mul_of_nonneg_left _ hn
    have h := log_le_log (by positivity : (0:ℝ) < ((z^128:ℕ):ℝ))
      (Nat.cast_le.mpr (le_of_not_ge hd))
    rw [Nat.cast_pow, log_pow, Nat.cast_prod, log_prod (by
      intro p hp
      exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE
        (mem_sdiff.mp (mem_powerset.mp hD hp)).1).ne_zero)] at h
    simpa using h
  have h := sum_le_sum hsmall
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_filter, ← prod_one_add] at h
  let S := ∑ D ∈ denominators r z (z^128), ∏ p ∈ D, 32 / (p:ℝ)
  change eulerMass r z * (128 * log z) ≤ S * (128 * log z) + _ at h
  apply le_of_mul_le_mul_right _ hl
  change eulerMass r z * log z ≤ 2 * S * log z
  change _ ≤ eulerMass r z * (64 * log z) at hm
  linarith only [h,hm]

/-- The mass of a truncated Euler product suffices for an arbitrarily fixed
initial interval to be excluded from the available primes. -/
theorem sieve_mass {r z : ℕ} (hr : 32 ≤ r) (hz : r ≤ z) :
    (log z)^16 ≤ (2 * exp (16 * (log 4 + ∑ p ∈ r.primesLE, 1 / (p:ℝ)))) *
      ∑ D ∈ denominators r z (z^128), ∏ p ∈ D, 32 / (p : ℝ) := by
  apply (eulerMass_lower hr hz).trans
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (eulerMass_tail (by omega)) (exp_pos _).le

end
end Erdos431
