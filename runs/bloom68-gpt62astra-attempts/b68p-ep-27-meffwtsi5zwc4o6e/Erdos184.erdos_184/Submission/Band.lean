import Submission.Core

/-!
# Selecting a degree band

At scale `D j = n ^ (1 / R ^ j)` write `A j` for the number of degrees at
least `D j`. Instead of searching for the first plateau, maximize the weighted
count `A (i+1) / Q ^ i`. Comparing with the preceding scale makes the high tail
small; comparing with a later scale controls the entire low-threshold tail.
Comparison with the initial scale keeps the selected degree sufficiently large.
-/

namespace EG

/-- Vertices with degree at least the real threshold `a`. -/
noncomputable def degreeTail (S : VS) (f : ℕ → ℕ) (a : ℝ) : VS :=
  S.filter fun x ↦ a ≤ (f x : ℝ)

/-- Vertices in the half-open degree interval `[d, d ^ R)`. -/
noncomputable def degreeBand (S : VS) (f : ℕ → ℕ) (d R : ℝ) : VS :=
  S.filter fun x ↦ d ≤ (f x : ℝ) ∧ (f x : ℝ) < d ^ R

lemma degreeTail_antitone (S : VS) (f : ℕ → ℕ) : Antitone (degreeTail S f) :=
  fun _ _ hab ↦ Finset.monotone_filter_right S fun _ _ hx ↦ hab.trans hx

private lemma band_add_high (S : VS) (f : ℕ → ℕ) {d R : ℝ} (hd : d ≤ d ^ R) :
    (degreeBand S f d R).card + (degreeTail S f (d ^ R)).card = (degreeTail S f d).card := by
  have he : degreeBand S f d R = degreeTail S f d \ degreeTail S f (d ^ R) := by
    ext x
    simp only [degreeBand, degreeTail, Finset.mem_sdiff, Finset.mem_filter]
    grind
  rw [he]
  exact Finset.card_sdiff_add_card_eq_card (degreeTail_antitone S f hd)

/-- The output, with `B = degreeBand S f d R`, `T = degreeTail S f (d^θ)` and
`H = degreeTail S f (d^R)`. The bound on the initial tail also preserves any
stronger lower bound one may know for its size. -/
structure DegreeBandBounds (S : VS) (f : ℕ → ℕ) (R θ C d : ℝ) : Prop where
  exp_sqrt_le : Real.exp (Real.sqrt (Real.log S.card)) ≤ d
  le_top_scale : d ≤ (S.card : ℝ) ^ (1 / R)
  le_order : d ≤ (S.card : ℝ)
  seed_le_twice_band : ((degreeTail S f ((S.card : ℝ) ^ (1 / R))).card : ℝ) ≤
    2 * (degreeBand S f d R).card
  band_large : (S.card : ℝ) / (2 * Real.log S.card ^ 3) ≤ (degreeBand S f d R).card
  tail_le : ((degreeTail S f (d ^ θ)).card : ℝ) ≤ C * (degreeBand S f d R).card
  high_le : ((degreeTail S f (d ^ R)).card : ℝ) ≤ (degreeBand S f d R).card / (63 : ℝ)

/-- In the usual range `θ ≤ 1` the band is contained in `T`. -/
lemma DegreeBandBounds.band_subset_tail {S : VS} {f : ℕ → ℕ} {R θ C d : ℝ}
    (h : DegreeBandBounds S f R θ C d) (hθ : θ ≤ 1) :
    degreeBand S f d R ⊆ degreeTail S f (d ^ θ) := by
  have hd : 1 ≤ d := (Real.one_le_exp (Real.sqrt_nonneg _)).trans h.exp_sqrt_le
  exact Finset.monotone_filter_right S fun _ _ hx ↦ (Real.rpow_le_self_of_one_le hd hθ).trans hx.1

/-- A bounded sequence starting with `A 0 = 0 < A 1` has a peak after
geometric weighting. No monotonicity assumption is needed. -/
private lemma weighted_peak {A : ℕ → ℝ} {U Q : ℝ} (hQ : 1 < Q)
    (hA : ∀ j, A j ≤ U) (h₀ : A 0 = 0) (h₁ : 0 < A 1) :
    ∃ i : ℕ, A 1 * Q ^ i ≤ A (i + 1) ∧ A i * Q ≤ A (i + 1) ∧
      ∀ k : ℕ, A (i + 1 + k) ≤ A (i + 1) * Q ^ k := by
  have hQ₀ := zero_lt_one.trans hQ
  let v (j : ℕ) := A (j + 1) / Q ^ j
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (U / A 1) hQ
  have hcut : U ≤ A 1 * Q ^ m := by simpa [mul_comm] using ((div_lt_iff₀ h₁).mp hm).le
  have hz : 0 ∈ Finset.range (m + 1) := by simp
  obtain ⟨i, _, hi⟩ := (Finset.range (m + 1)).exists_max_image v ⟨0, hz⟩
  have hmax (j : ℕ) : v j ≤ v i := by
    by_cases hj : j ∈ Finset.range (m + 1)
    · exact hi j hj
    · have hmj : m ≤ j := by simp only [Finset.mem_range] at hj; omega
      apply le_trans _ (hi 0 hz)
      change A (j + 1) / Q ^ j ≤ A (0 + 1) / Q ^ 0
      simp only [zero_add, pow_zero, div_one]
      exact (div_le_iff₀ (pow_pos hQ₀ _)).2 ((hA _).trans (hcut.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ.le hmj) h₁.le)))
  refine ⟨i, ?_, ?_, fun k ↦ ?_⟩
  · apply (le_div_iff₀ (pow_pos hQ₀ _)).mp
    simpa [v] using hmax 0
  · cases i with
    | zero => simpa [h₀] using h₁.le
    | succ j =>
      have h := hmax j
      change A (j + 1) / Q ^ j ≤ A (j + 1 + 1) / Q ^ (j + 1) at h
      rwa [pow_succ', ← div_div, div_le_div_iff_of_pos_right (pow_pos hQ₀ j), le_div_iff₀ hQ₀] at h
  · have h := hmax (i + k)
    change A (i + k + 1) / Q ^ (i + k) ≤ A (i + 1) / Q ^ i at h
    rw [pow_add, mul_comm (Q ^ i), ← div_div, div_le_div_iff_of_pos_right (pow_pos hQ₀ i),
      div_le_iff₀ (pow_pos hQ₀ k)] at h
    simpa only [Nat.add_right_comm i k 1] using h

/-- The growth budget controls the height of the maximizing scale. -/
private lemma scale_lower {n R Q : ℝ} {i : ℕ} (hn : 0 < n) (hR : 1 < R)
    (hRQ : R ^ 12 ≤ Q) (hlog : R ^ 2 ≤ Real.log n) (hbudget : Q ^ i ≤ Real.log n ^ 3) :
    Real.exp (Real.sqrt (Real.log n)) ≤ n ^ (1 / R ^ (i + 1)) := by
  have hR₀ := zero_lt_one.trans hR
  have hL := (sq_nonneg R).trans hlog
  have hscale : R ^ (i + 1) ≤ Real.sqrt (Real.log n) := by
    apply Real.le_sqrt_of_sq_le
    by_cases hi : i = 0
    · simpa [hi] using hlog
    · apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hL
      calc
        ((R ^ (i + 1)) ^ 2) ^ 3 = R ^ ((i + 1) * 2 * 3) := by rw [pow_mul, pow_mul]
        _ ≤ R ^ (12 * i) := pow_le_pow_right₀ hR.le (by omega)
        _ = (R ^ 12) ^ i := pow_mul _ _ _
        _ ≤ Q ^ i := pow_le_pow_left₀ (by positivity) hRQ _
        _ ≤ Real.log n ^ 3 := hbudget
  rw [Real.rpow_def_of_pos hn, Real.exp_le_exp, mul_one_div, le_div_iff₀ (pow_pos hR₀ _)]
  exact (mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hL)

/-- Quantitative form. `Q` is the per-scale penalty, and `k` is the number
of scales needed to reach the exponent `θ`. The size threshold depends only
on `R`, and the tail constant is `2 * Q ^ k`. -/
theorem exists_degreeBand_of_log {S : VS} {f : ℕ → ℕ} {R θ Q : ℝ} {k : ℕ}
    (hR : 1 < R) (h64 : 64 ≤ Q) (hRQ : R ^ 12 ≤ Q) (hθ : 1 / R ^ k ≤ θ)
    (hn : R ^ 2 ≤ Real.log S.card) (hdeg : ∀ x ∈ S, f x < S.card)
    (hmass : (S.card : ℝ) / Real.log S.card ^ 3 ≤
      (degreeTail S f ((S.card : ℝ) ^ (1 / R))).card) :
    ∃ d : ℝ, DegreeBandBounds S f R θ (2 * Q ^ k) d := by
  let n : ℝ := S.card
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  have hR₀ := zero_lt_one.trans hR
  have hL : 0 < Real.log n := (sq_pos_of_pos hR₀).trans_le hn
  have hn₁ := ((Real.log_pos_iff hn₀).mp hL).le
  have hnpos := zero_lt_one.trans_le hn₁
  have hQ : 1 < Q := lt_of_lt_of_le (by norm_num) h64
  have hQ₀ := zero_lt_one.trans hQ
  let D (j : ℕ) := n ^ (1 / R ^ j)
  let A (j : ℕ) : ℝ := (degreeTail S f (D j)).card
  have hA (j : ℕ) : A j ≤ n := Nat.cast_le.mpr (Finset.card_filter_le ..)
  have hA₀ : A 0 = 0 := by
    have he : degreeTail S f n = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx ↦
      (Nat.cast_lt.mpr (hdeg x hx) : (f x : ℝ) < n).not_ge
    simp [A, D, he]
  have hstart : n / Real.log n ^ 3 ≤ A 1 := by simpa [A, D, n] using hmass
  have hA₁ : 0 < A 1 := (div_pos hnpos (pow_pos hL 3)).trans_le hstart
  obtain ⟨i, hseed, hjump, hlater⟩ := weighted_peak hQ hA hA₀ hA₁
  have hbudget : Q ^ i ≤ Real.log n ^ 3 := by
    have h := (mul_le_mul_of_nonneg_right hstart (pow_nonneg hQ₀.le i)).trans (hseed.trans (hA _))
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hL 3)] at h
    exact (mul_le_mul_iff_right₀ hnpos).mp h
  let d := D (i + 1)
  have hd₁ : 1 ≤ d := Real.one_le_rpow hn₁ (one_div_nonneg.mpr (pow_nonneg hR₀.le _))
  have hdR : d ^ R = D i := by
    change (n ^ (1 / R ^ (i + 1))) ^ R = n ^ (1 / R ^ i)
    rw [← Real.rpow_mul hn₀, pow_succ]
    congr 1
    field_simp
  have hnext : D (i + 1 + k) ≤ d ^ θ := by
    calc
      D (i + 1 + k) = d ^ (1 / R ^ k) := by
        change n ^ (1 / R ^ (i + 1 + k)) = (n ^ (1 / R ^ (i + 1))) ^ (1 / R ^ k)
        rw [← Real.rpow_mul hn₀, pow_add, one_div_mul_one_div]
      _ ≤ d ^ θ := Real.rpow_le_rpow_of_exponent_le hd₁ hθ
  have hdtop : d ≤ n ^ (1 / R) := by
    have hri : R ≤ R ^ (i + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hR.le (show 1 ≤ i + 1 by omega)
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (one_div_le_one_div_of_le hR₀ hri)
  let b : ℝ := (degreeBand S f d R).card
  have hsplit : b + A i = A (i + 1) := by
    have he := band_add_high S f (Real.self_le_rpow_of_one_le hd₁ hR.le)
    rw [hdR] at he
    change ((degreeBand S f d R).card : ℝ) + (degreeTail S f (D i)).card = (degreeTail S f d).card
    exact_mod_cast he
  have hAi : 0 ≤ A i := Nat.cast_nonneg _
  have hheavy : A i * 64 ≤ A (i + 1) := (mul_le_mul_of_nonneg_left h64 hAi).trans hjump
  have htwo : A (i + 1) ≤ 2 * b := by linarith only [hsplit, hheavy, hAi]
  have hfirst : A 1 ≤ 2 * b :=
    ((le_mul_of_one_le_right hA₁.le (one_le_pow₀ hQ.le)).trans hseed).trans htwo
  refine ⟨d, scale_lower hnpos hR hRQ hn hbudget, hdtop,
    hdtop.trans (Real.rpow_le_self_of_one_le hn₁ ((div_le_one hR₀).2 hR.le)), ?_, ?_, ?_, ?_⟩
  · simpa only [A, D, pow_one] using hfirst
  · change n / (2 * Real.log n ^ 3) ≤ b
    rw [mul_comm (2 : ℝ), ← div_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith only [hstart, hfirst]
  · calc
      ((degreeTail S f (d ^ θ)).card : ℝ) ≤ A (i + 1 + k) :=
        Nat.cast_le.mpr (Finset.card_le_card (degreeTail_antitone S f hnext))
      _ ≤ A (i + 1) * Q ^ k := hlater k
      _ ≤ (2 * b) * Q ^ k := mul_le_mul_of_nonneg_right htwo (pow_nonneg hQ₀.le _)
      _ = 2 * Q ^ k * b := by ring
  · change ((degreeTail S f (d ^ R)).card : ℝ) ≤ b / 63
    rw [hdR]
    change A i ≤ b / 63
    linarith only [hsplit, hheavy]

/-- For *any* fixed `R > 1` and `θ > 0` the parameters in
`exists_degreeBand_of_log` can be chosen independently of the vertex set. -/
theorem exists_degreeBand_constant {R θ : ℝ} (hR : 1 < R) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : VS) (f : ℕ → ℕ), R ^ 2 ≤ Real.log S.card →
      (∀ x ∈ S, f x < S.card) →
      (S.card : ℝ) / Real.log S.card ^ 3 ≤ (degreeTail S f ((S.card : ℝ) ^ (1 / R))).card →
      ∃ d : ℝ, DegreeBandBounds S f R θ C d := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / θ) hR
  have hblock := (one_div_le (pow_pos (zero_lt_one.trans hR) k) hθ).2 hk.le
  let Q := max (64 : ℝ) (R ^ 12)
  have h64 : 64 ≤ Q := le_max_left ..
  have hQ : 0 < Q := lt_of_lt_of_le (by norm_num) h64
  exact ⟨2 * Q ^ k, by positivity, fun _ _ hn hdeg hmass ↦
    exists_degreeBand_of_log hR h64 (le_max_right ..) hblock hn hdeg hmass⟩

/-- The width exponent from §2 of `Erdos184LiveStack.md`. -/
noncomputable def bandR : ℝ := (2 : ℝ) ^ (1 / 128 : ℝ)

/-- The exponent for the extended tail. -/
noncomputable def bandTheta : ℝ := 1 / 1024

/-- An absolute tail-to-band factor for `bandR` and `bandTheta`. -/
noncomputable def bandC : ℝ := 2 * (64 : ℝ) ^ (1280 : ℕ)

lemma one_lt_bandR : 1 < bandR := Real.one_lt_rpow (by norm_num) (by norm_num)

lemma bandR_pow_1280 : bandR ^ 1280 = 1024 := by
  rw [bandR, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Fixed-constant degree-band lemma. Only `n ≥ 9` is required. -/
theorem exists_degreeBand {S : VS} {f : ℕ → ℕ} (hn : 9 ≤ S.card)
    (hdeg : ∀ x ∈ S, f x < S.card)
    (hmass : (S.card : ℝ) / Real.log S.card ^ 3 ≤
      (degreeTail S f ((S.card : ℝ) ^ (1 / bandR))).card) :
    ∃ d : ℝ, DegreeBandBounds S f bandR bandTheta bandC d := by
  have hlog : bandR ^ 2 ≤ Real.log S.card := by
    have hR : bandR ^ 2 ≤ 2 := by
      rw [bandR, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have he : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      exact (mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le).trans_eq (by norm_num)
    have hn' : (9 : ℝ) ≤ S.card := by exact_mod_cast hn
    exact hR.trans (by simpa using Real.log_le_log (Real.exp_pos _) (he.trans hn'))
  apply exists_degreeBand_of_log (Q := 64) (k := 1280) one_lt_bandR le_rfl _ _ hlog hdeg hmass
  · rw [bandR, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    exact (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)).trans (by norm_num)
  · rw [bandR_pow_1280, bandTheta]

open Filter in
/-- Eventual version with the ambient order as a separate variable. -/
theorem eventually_exists_degreeBand :
    ∀ᶠ n : ℕ in atTop, ∀ (S : VS) (f : ℕ → ℕ), S.card = n → (∀ x ∈ S, f x < n) →
      (n : ℝ) / Real.log n ^ 3 ≤ (degreeTail S f ((n : ℝ) ^ (1 / bandR))).card →
      ∃ d : ℝ, DegreeBandBounds S f bandR bandTheta bandC d := by
  filter_upwards [eventually_ge_atTop 9] with n hn S f hcard hdeg hmass
  subst n
  exact exists_degreeBand hn hdeg hmass

end EG
