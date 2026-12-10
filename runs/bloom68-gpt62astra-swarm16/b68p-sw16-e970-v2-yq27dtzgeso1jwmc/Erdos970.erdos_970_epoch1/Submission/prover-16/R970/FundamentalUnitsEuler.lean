import Submission.R970.EulerBridge2

/-!
# Euler–Rosser descent with separate prime labels and local denominators

`ps` contains the distinct primes used to form the moduli. The analytic kernel
instead reads `ps.map den`, which need not be a list of primes or be nodup.
-/
namespace Erdos970.FundamentalUnits
open EulerLoss EulerBridge Rosser Finset
noncomputable section

/-- Single forced hit in the local model. -/
abbrev g (den : ℕ → ℕ) (p : ℕ) : ℝ := recip (den p)

/-- Model value of the monomial indexed by `d`. -/
def model (den : ℕ → ℕ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, g den p

/-- Density of the empty hit mask. -/
def euler (den : ℕ → ℕ) (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - g den p)

/-- Look up a suffix by the *prime label*, then convert it to denominators. -/
def denAfter (den : ℕ → ℕ) (ps : List ℕ) : CostMap := fun p => (after ps p).map den

@[simp] theorem model_one (den : ℕ → ℕ) : model den 1 = 1 := by simp [model]

theorem model_mul_prime (den : ℕ → ℕ) {d p : ℕ} (hp : p.Prime) (hd : d ≠ 0)
    (hpd : ¬p ∣ d) : model den (d * p) = model den d * g den p := by
  have hn : p ∉ d.primeFactors := fun h => hpd (Nat.dvd_of_mem_primeFactors h)
  rw [model, Nat.primeFactors_mul hd hp.ne_zero, hp.primeFactors, Finset.union_comm,
    Finset.singleton_union, prod_insert hn, mul_comm]
  rfl

theorem v_map_sort (den : ℕ → ℕ) (P : Finset ℕ) :
    v ((P.sort (· ≥ ·)).map den) = euler den P := by
  have h (L : List ℕ) : v (L.map den) = (L.map fun p => 1 - g den p).prod := by
    induction L with
    | nil => rfl
    | cons p l ih => simp [v, ih, g, recip]
  rw [h, ← List.prod_toFinset (fun p => 1 - g den p) (sort_nodup ..), sort_toFinset, euler]

lemma one_sub_recip_pos_of_gt {n : ℕ} (hn : 1 < n) : 0 < 1 - recip n := by
  have h : (1 : ℝ) < n := by exact_mod_cast hn
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans h)).mpr h)

lemma v_bounds_of_gt {L : List ℕ} (h : ∀ n ∈ L, 1 < n) : 0 < v L ∧ v L ≤ 1 := by
  induction L with
  | nil => norm_num [v]
  | cons n l ih =>
    have ht := ih (fun q hq => h q (.tail _ hq))
    refine ⟨mul_pos (one_sub_recip_pos_of_gt (h n (.head _))) ht.1, ?_⟩
    calc v (n :: l) ≤ 1 * v l := mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) ht.1.le
      _ ≤ 1 := by simpa using ht.2

/-- No primality or nodup condition on the analytic kernel. -/
lemma W_nonneg_of_gt {L : List ℕ} (h : ∀ n ∈ L, 1 < n) (b : Bool) (S : ℝ) :
    0 ≤ W L b S := by
  induction L generalizing b S with
  | nil => simp [W]
  | cons n l ih =>
    have ht := fun q (hq : q ∈ l) => h q (.tail n hq)
    have hv := (v_bounds_of_gt ht).1.le
    cases b <;> simp only [W]
    · exact add_nonneg (ih ht ..) (mul_nonneg (by positivity) (ih ht ..))
    · split_ifs
      · exact add_nonneg (ih ht ..) (mul_nonneg (by positivity) (le_min hv (ih ht ..)))
      · exact add_nonneg (ih ht ..) (mul_nonneg (by positivity) hv)

/-- Both root losses are `O(v L / B)` even for repeated denominators. -/
theorem W_relative_of_gt {L : List ℕ} (h : ∀ n ∈ L, 1 < n) {B : ℝ}
    (hB : 3 ≤ B) (b : Bool) : W L b (B * a L) ≤ (4 / B) * v L := by
  have hv := (v_bounds_of_gt h).1
  have ha : 0 < a L := one_div_pos.mpr hv
  have hB' : 0 < B := by linarith
  let S := B * a L
  have hS : 3 * a L ≤ S := mul_le_mul_of_nonneg_right hB ha.le
  have hS' : 0 < S := mul_pos hB' ha
  have he : 4 / S = (4 / B) * v L := by dsimp [S,a]; field_simp
  apply le_trans _ he.le
  cases b with
  | false =>
    exact (W_le_two_div h (by change 2*a L ≤ S; linarith)).trans
      (div_le_div_of_nonneg_right (by norm_num) hS'.le)
  | true =>
    -- A dummy denominator only in the loss kernel, never in a modulus.
    have h2 : a (2 :: L) = 2 * a L := by
      norm_num [a, v, div_eq_mul_inv, mul_inv_rev, mul_comm]
    have hu := @W_le_two_div (2 :: L) (List.forall_mem_cons.mpr ⟨by norm_num, h⟩)
      (S + a L) (by rw [h2]; linarith)
    rw [W, add_sub_cancel_right] at hu
    norm_num at hu
    have hw := W_nonneg_of_gt h false (S + a L)
    calc W L true S ≤ 4 / (S + a L) := by
           rw [show 4 / (S + a L) = 2 * (2 / (S + a L)) by ring]; linarith
      _ ≤ 4 / S := div_le_div_of_nonneg_left (by norm_num) hS' (by linarith)

private theorem model_sift_aux (den : ℕ → ℕ) (ps : List ℕ) (d : ℕ) (b : Bool)
    (S : ℝ) (sm : CostMap) (hsm : ∀ t ∈ ps, sm t = denAfter den ps t)
    (hn : ps.Nodup) (hd : d ≠ 0) (hp : ∀ p ∈ ps, p.Prime ∧ ¬p ∣ d) :
    siftFormula (optCut S sm) (model den) ps d b = model den d *
      (v (ps.map den) + if b then W (ps.map den) b (available S sm d)
                         else -W (ps.map den) b (available S sm d)) := by
  induction ps generalizing d b with
  | nil => cases b <;> simp [siftFormula, v, W]
  | cons p ps ih =>
    have h := hp p (.head _)
    have ht := fun q hq => hp q (.tail _ hq)
    have ht' := tailFacts hn h.1 ht
    obtain ⟨hnp, hn'⟩ := List.nodup_cons.mp hn
    have hsp : sm p = ps.map den := by simpa [denAfter,after] using hsm p (.head _)
    have hst (t) (hm : t ∈ ps) : sm t = denAfter den ps t := by
      simpa [denAfter,after,show t≠p from fun he => hnp (he ▸ hm)] using hsm t (.tail _ hm)
    have h₀ := ih d b hst hn' hd ht
    have h₁ := ih (d*p) (!b) hst hn' (mul_ne_zero hd h.1.ne_zero) ht'
    rw [available_mul_prime h.1 hd h.2, cost, hsp, model_mul_prime den h.1 hd h.2] at h₁
    cases b with
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h₀ h₁
      simp only [siftFormula, h₀, h₁, List.map_cons, v, W, Bool.false_eq_true, ↓reduceIte, g, recip]
      ring
    | true =>
      have hbranch : (if optCut S sm d p then W (ps.map den) false (available S sm d - a (ps.map den))
          else v (ps.map den)) = (if 3*a (ps.map den) ≤ available S sm d then
          min (v (ps.map den)) (W (ps.map den) false (available S sm d - a (ps.map den)))
          else v (ps.map den)) := by
        simp only [optCut, cost, hsp, decide_eq_true_eq]
        by_cases h₃ : 3 * a (ps.map den) ≤ available S sm d
        · simp only [h₃, true_and, if_true]
          by_cases hc : W (ps.map den) false (available S sm d - a (ps.map den)) ≤ v (ps.map den)
          · rw [if_pos hc, min_eq_right hc]
          · rw [if_neg hc, min_eq_left (le_of_not_ge hc)]
        · simp [h₃]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h₀ h₁
      simp only [siftFormula, h₀, h₁, List.map_cons, v, W, ↓reduceIte, ← hbranch, g, recip]
      split_ifs <;> ring

/-- Exact signed model error, with the *same cutoff* that acts on real prime labels. -/
theorem model_sift_root (den : ℕ → ℕ) (ps : List ℕ) (S : ℝ) (b : Bool) (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime) :
    siftFormula (optCut S (denAfter den ps)) (model den) ps 1 b =
      v (ps.map den) + if b then W (ps.map den) b S else -W (ps.map den) b S := by
  simpa [available,spent] using model_sift_aux den ps 1 b S (denAfter den ps) (fun _ _ => rfl)
    hn one_ne_zero (fun p hm => ⟨hp p hm,(hp p hm).not_dvd_one⟩)

end
end Erdos970.FundamentalUnits
