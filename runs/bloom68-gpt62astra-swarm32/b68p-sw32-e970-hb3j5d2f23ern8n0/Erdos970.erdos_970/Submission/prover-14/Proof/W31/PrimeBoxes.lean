import Submission.Proof.W31.PassState
import Submission.Proof.Work31.Mertens

/-!
# Reciprocal prime mass in open logarithmic boxes

`primeBox s a b` consists of the natural primes strictly between `exp (a*s)` and
`exp (b*s)`. We first remove the higher prime powers from the bounded-error
Mertens estimate for `Λ(n)/n`. For `log 2 ≤ a*s < b*s` the resulting `log p / p`
mass differs from `(b-a)*s` by an absolute constant. Comparing `log p` to the two
endpoints gives `eventually_primeBoxMass_bounds` with one cutoff for all allowed boxes.

`eventually_movingPrimePrefixMass_lower` applies the same estimate to separated
subboxes. It bounds the reciprocal-product weight of strictly decreasing lists
without imposing any Rosser passage conditions.
-/

namespace Pass31

open Filter Finset Real
open scoped ArithmeticFunction

/-- The **open** prime box on the real logarithmic scale `s`, including neither endpoint. -/
noncomputable def primeBox (s a b : ℝ) : Finset ℕ :=
  Nat.primesBelow ⌈exp (b * s)⌉₊ \ Nat.primesLE ⌊exp (a * s)⌋₊

@[simp] theorem mem_primeBox {s a b : ℝ} {p : ℕ} :
    p ∈ primeBox s a b ↔ p.Prime ∧ exp (a * s) < p ∧ (p : ℝ) < exp (b * s) := by
  rw [primeBox, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesLE, Nat.lt_ceil,
    Nat.le_floor_iff (exp_pos _).le]
  grind

/-- The harmonic mass of the whole finite box, not of an arbitrary subset. -/
noncomputable def primeBoxMass (s a b : ℝ) : ℝ := ∑ p ∈ primeBox s a b, (1 : ℝ) / p

theorem primeBox_mono {s a a' b b' : ℝ} (hs : 0 ≤ s) (ha : a' ≤ a) (hb : b ≤ b') :
    primeBox s a b ⊆ primeBox s a' b' := by
  intro p hp
  obtain ⟨hp, hl, hr⟩ := mem_primeBox.mp hp
  exact mem_primeBox.mpr ⟨hp, (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hs)).trans_lt hl,
    hr.trans_le (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb hs))⟩

theorem primeBoxMass_mono {s a a' b b' : ℝ} (hs : 0 ≤ s) (ha : a' ≤ a) (hb : b ≤ b') :
    primeBoxMass s a b ≤ primeBoxMass s a' b' :=
  sum_le_sum_of_subset_of_nonneg (primeBox_mono hs ha hb) fun _ _ _ ↦ by positivity

/-- Bounded-error Mertens for the primes alone. The summable correction is exactly
`Λ(n)/n` on non-primes, i.e. the terms from prime powers of exponent at least two. -/
theorem exists_primeLogSum_discrepancy : ∃ K > (0 : ℝ), ∀ {n : ℕ}, 2 ≤ n →
    |(∑ p ∈ n.primesLE, log p / p) - log n| ≤ K := by
  let f (n : ℕ) : ℝ := (if n.Prime then 0 else Λ n) / n
  have hf : Summable f := by
    have h₁ (n : ℕ) : (n : ZMod 1) = 0 := Subsingleton.elim _ _
    simpa [f, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, h₁] using
      ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  have hf₀ (n : ℕ) : 0 ≤ f n := by
    dsimp only [f]; positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  obtain ⟨C, hC, hM⟩ := Erdos970.Mertens31.mertensEstimate
  refine ⟨C + ∑' n, f n, add_pos_of_pos_of_nonneg hC (tsum_nonneg hf₀), ?_⟩
  intro n hn
  have hsplit : (∑ p ∈ n.primesLE, log p / p) + ∑ k ∈ Icc 1 n, f k =
      Erdos970.Mertens31.mertensPartialSum n := by
    rw [Nat.primesLE_eq_filter_Icc_one, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.Prime <;> simp [f, hk, ArithmeticFunction.vonMangoldt_apply_prime]
  have h := abs_le.mp (hM hn)
  have hle := hf.sum_le_tsum (Icc 1 n) (fun k _ ↦ hf₀ k)
  have hnon := sum_nonneg (s := Icc 1 n) (fun k _ ↦ hf₀ k)
  exact abs_le.mpr ⟨by linarith only [h.1, hsplit, hle],
    by linarith only [h.2, hsplit, hnon, hle]⟩

/-- If `exp u` is between `n` and `n+1`, replacing `log n` by `u` costs at most `log 2`.
This applies to both roundings, even when the real endpoint is a natural prime. -/
private theorem rounded_log_le {u : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hl : (n : ℝ) ≤ exp u) (hr : exp u ≤ n + 1) :
    log n ≤ u ∧ u ≤ log n + log 2 := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  refine ⟨(log_le_iff_le_exp hn₀).mpr hl, ?_⟩
  rw [← log_mul hn₀.ne' (by norm_num : (2 : ℝ) ≠ 0), le_log_iff_exp_le (by positivity)]
  linarith

/-- Absolute discrepancy for the weighted mass in an open box, uniform in *both* endpoints. -/
theorem exists_primeBox_log_discrepancy : ∃ K > (0 : ℝ), ∀ {s a b : ℝ},
    log 2 ≤ a * s → a * s < b * s →
      |(∑ p ∈ primeBox s a b, log p / p) - (b - a) * s| ≤ K := by
  obtain ⟨C, hC, hM⟩ := exists_primeLogSum_discrepancy
  refine ⟨2 * C + log 2, by positivity, ?_⟩
  intro s a b ha hab
  let n := ⌊exp (a * s)⌋₊
  let m := ⌈exp (b * s)⌉₊ - 1
  have hn : 2 ≤ n := Nat.le_floor (by simpa using (log_le_iff_le_exp (by norm_num)).mp ha)
  have hlt := Nat.floor_lt_ceil_of_lt_of_pos (exp_lt_exp.mpr hab) (exp_pos _)
  have hnm : n ≤ m := by dsimp [m, n]; omega
  have hm : m + 1 = ⌈exp (b * s)⌉₊ := by dsimp [m]; omega
  have hl := rounded_log_le hn (Nat.floor_le (exp_pos _).le) (Nat.lt_floor_add_one _).le
  have hm' : m < ⌈exp (b * s)⌉₊ := by omega
  have hr := rounded_log_le (hn.trans hnm) (Nat.lt_ceil.mp hm').le
    (show exp (b * s) ≤ (m : ℝ) + 1 by rw [← Nat.cast_add_one, hm]; exact Nat.le_ceil _)
  rw [primeBox, Nat.primesBelow_eq_primesLE_sub_one, sum_sdiff_eq_sub (Nat.primesLE_mono hnm)]
  obtain ⟨hnlo, hnhi⟩ := abs_le.mp (hM hn)
  obtain ⟨hmlo, hmhi⟩ := abs_le.mp (hM (hn.trans hnm))
  exact abs_le.mpr ⟨by linarith only [hmlo, hnhi, hr.2, hl.1],
    by linarith only [hmhi, hnlo, hl.2, hr.1]⟩

private theorem primeBox_log_sandwich (s a b : ℝ) :
    a * s * primeBoxMass s a b ≤ ∑ p ∈ primeBox s a b, log p / p ∧
    (∑ p ∈ primeBox s a b, log p / p) ≤ b * s * primeBoxMass s a b := by
  simp only [primeBoxMass, mul_sum, mul_one_div]
  constructor <;> refine sum_le_sum fun p hp ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
  · obtain ⟨hp, hl, _⟩ := mem_primeBox.mp hp
    exact ((lt_log_iff_exp_lt (Nat.cast_pos.mpr hp.pos)).mpr hl).le
  · obtain ⟨hp, _, hr⟩ := mem_primeBox.mp hp
    exact ((log_lt_iff_lt_exp (Nat.cast_pos.mpr hp.pos)).mpr hr).le

/-- A single cutoff works for all lower endpoints `a ≥ L` and all log-widths `b - a ≥ η`.
No upper bound on `b` is needed for this endpoint-dependent comparison. -/
theorem eventually_primeBoxMass_compare {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∀ᶠ s : ℝ in atTop, ∀ {a b : ℝ}, L ≤ a → η ≤ b - a →
      (b - a) / (2 * b) ≤ primeBoxMass s a b ∧ primeBoxMass s a b ≤ 2 * (b - a) / a := by
  obtain ⟨K, _, hK⟩ := exists_primeBox_log_discrepancy
  filter_upwards [eventually_ge_atTop (log 2 / L), eventually_ge_atTop (2 * K / η),
    eventually_gt_atTop (0 : ℝ)] with s hsL hsη hs
  intro a b ha hw
  have ha₀ := hL.trans_le ha
  have hab : a < b := by linarith
  have hb₀ := ha₀.trans hab
  have hl : log 2 ≤ a * s := calc
    _ ≤ s * L := (div_le_iff₀ hL).mp hsL
    _ ≤ _ := by rw [mul_comm]; gcongr
  have he : 2 * K ≤ (b - a) * s := calc
    _ ≤ s * η := (div_le_iff₀ hη).mp hsη
    _ ≤ _ := by rw [mul_comm]; gcongr
  have h := abs_le.mp (hK hl (mul_lt_mul_of_pos_right hab hs))
  have hw' := primeBox_log_sandwich s a b
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2 * b)).mpr
    apply le_of_mul_le_mul_right _ hs
    linarith only [h.1, he, hw'.2]
  · apply (le_div_iff₀ ha₀).mpr
    apply le_of_mul_le_mul_right _ hs
    linarith only [h.2, he, hw'.1, mul_nonneg (sub_nonneg.mpr hab.le) hs.le]

/-- Uniform two-sided constants on a positive compact range with a minimum log-width.
The endpoint quantifiers are **inside** `∀ᶠ s`, so both may be chosen after `s`. -/
theorem eventually_primeBoxMass_bounds {L U η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∀ᶠ s : ℝ in atTop, ∀ {a b : ℝ}, L ≤ a → b ≤ U → η ≤ b - a →
      η / (2 * U) ≤ primeBoxMass s a b ∧ primeBoxMass s a b ≤ 2 * (U - L) / L := by
  filter_upwards [eventually_primeBoxMass_compare hL hη] with s h
  intro a b ha hb hw
  have hba := hη.trans_le hw
  have hb₀ : 0 < b := by linarith
  obtain ⟨hl, hr⟩ := h ha hw
  exact ⟨(div_le_div₀ hba.le hw (by positivity) (by gcongr)).trans hl,
    hr.trans (div_le_div₀ (by linarith) (by linarith) hL ha)⟩

/-- A fixed open shell has positive reciprocal mass and finite upper mass eventually. -/
theorem eventually_primeBoxMass_fixed {c d : ℝ} (hc : 0 < c) (hcd : c < d) :
    ∀ᶠ s : ℝ in atTop, (d - c) / (2 * d) ≤ primeBoxMass s c d ∧
      primeBoxMass s c d ≤ 2 * (d - c) / c := by
  filter_upwards [eventually_primeBoxMass_compare hc (sub_pos.mpr hcd)] with s h
  exact h le_rfl le_rfl

/-- The two endpoints may vary independently in two fixed separated compact ranges. -/
theorem eventually_primeBoxMass_Icc {a₀ a₁ b₀ b₁ : ℝ} (ha₀ : 0 < a₀) (hgap : a₁ < b₀) :
    ∀ᶠ s : ℝ in atTop, ∀ a ∈ Set.Icc a₀ a₁, ∀ b ∈ Set.Icc b₀ b₁,
      (b₀ - a₁) / (2 * b₁) ≤ primeBoxMass s a b ∧ primeBoxMass s a b ≤ 2 * (b₁ - a₀) / a₀ := by
  filter_upwards [eventually_primeBoxMass_bounds (U := b₁) ha₀ (sub_pos.mpr hgap)] with s h
  intro a ha b hb
  exact h ha.1 hb.2 (sub_le_sub hb.1 ha.2)

/-- Uniform for any moving center in `[0.8,0.95]` and **every** fixed `δ > 0`.
Use the right half of the window so the lower exponent stays positive even for large `δ`. -/
theorem eventually_movingPrimeBoxMass_lower {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, ∀ a ∈ Set.Icc (4 / 5 : ℝ) (19 / 20),
      δ / (2 * (19 / 20 + δ)) ≤ primeBoxMass s (a - δ) (a + δ) := by
  filter_upwards [eventually_primeBoxMass_bounds (U := 19 / 20 + δ) (by norm_num : (0 : ℝ) < 4 / 5) hδ,
    eventually_ge_atTop (0 : ℝ)] with s h hs
  intro a ha
  exact (h ha.1 (add_le_add_left ha.2 _) (by linarith)).1.trans
    (primeBoxMass_mono hs (by linarith) le_rfl)

/- Products of boxes and decreasing bulk prefixes. -/

/-- Choose one prime per box, recording the choices in index order as a list. -/
noncomputable def primeBoxLists {m : ℕ} (s : ℝ) (l r : Fin m → ℝ) : Finset (List ℕ) :=
  (Fintype.piFinset fun i ↦ primeBox s (l i) (r i)).map ⟨List.ofFn, List.ofFn_injective⟩

theorem mem_primeBoxLists {m : ℕ} {s : ℝ} {l r : Fin m → ℝ} {ps : List ℕ} :
    ps ∈ primeBoxLists s l r ↔ ∃ f : Fin m → ℕ,
      (∀ i, f i ∈ primeBox s (l i) (r i)) ∧ List.ofFn f = ps := by
  simp only [primeBoxLists, Finset.mem_map, Fintype.mem_piFinset, Function.Embedding.coeFn_mk]

/-- Exact finite product formula. Disjointness is not needed for this identity. -/
theorem sum_primeBoxLists {m : ℕ} (s : ℝ) (l r : Fin m → ℝ) :
    (∑ ps ∈ primeBoxLists s l r, (1 : ℝ) / ps.prod) = ∏ i, primeBoxMass s (l i) (r i) := by
  simp only [primeBoxMass]
  rw [primeBoxLists, sum_map, prod_univ_sum (fun i ↦ primeBox s (l i) (r i))
    (fun _ p ↦ (1 : ℝ) / p)]
  simp only [Function.Embedding.coeFn_mk, List.prod_ofFn, Nat.cast_prod, prod_div_distrib,
    prod_const_one]

/-- Uniform positive product mass for any family of up to `M₀` boxes in the compact
range. In particular the bins can be pre-chosen and disjoint, or can move with `s`. -/
theorem eventually_primeBoxMass_prod_lower {L U η : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    (hη : 0 < η) (M₀ : ℕ) : ∃ c > (0 : ℝ), ∀ᶠ s : ℝ in atTop,
      ∀ m ≤ M₀, ∀ l r : Fin m → ℝ, (∀ i, L ≤ l i ∧ r i ≤ U ∧ η ≤ r i - l i) →
        c ≤ ∏ i, primeBoxMass s (l i) (r i) := by
  let h : ℝ := min 1 (η / (2 * U))
  have hh : 0 < h := lt_min zero_lt_one (div_pos hη (mul_pos zero_lt_two (hL.trans_le hLU)))
  refine ⟨h ^ M₀, pow_pos hh _, ?_⟩
  filter_upwards [eventually_primeBoxMass_bounds (U := U) hL hη] with s hs
  intro m hm l r hbox
  calc
    h ^ M₀ ≤ h ^ m := pow_le_pow_of_le_one hh.le (min_le_left ..) hm
    _ = ∏ _ : Fin m, h := by simp
    _ ≤ _ := prod_le_prod (fun _ _ ↦ hh.le) fun i _ ↦ (min_le_right ..).trans
      (hs (hbox i).1 (hbox i).2.1 (hbox i).2.2).1

/-- All strictly decreasing lists of exactly `m` primes in the one open box `(a,b)`.
In particular the primes are distinct; there is no multiplicity from permutations. -/
noncomputable def primePrefixes (s a b : ℝ) (m : ℕ) : Finset (List ℕ) :=
  (primeBoxLists s (fun _ : Fin m ↦ a) (fun _ ↦ b)).filter (List.Pairwise (· > ·))

@[simp] theorem mem_primePrefixes {s a b : ℝ} {m : ℕ} {ps : List ℕ} :
    ps ∈ primePrefixes s a b m ↔ ps.length = m ∧ ps.Pairwise (· > ·) ∧
      ∀ p ∈ ps, p ∈ primeBox s a b := by
  rw [primePrefixes, mem_filter]
  constructor
  · rintro ⟨h, hdec⟩
    obtain ⟨f, hf, rfl⟩ := mem_primeBoxLists.mp h
    exact ⟨List.length_ofFn, hdec, List.forall_mem_ofFn_iff.mpr hf⟩
  · rintro ⟨rfl, hdec, hmem⟩
    exact ⟨mem_primeBoxLists.mpr ⟨ps.get, fun i ↦ hmem _ (ps.get_mem i), List.ofFn_get _⟩, hdec⟩

/-- Reciprocal-product weight, with the empty prefix having weight `1`. -/
noncomputable def primePrefixMass (s a b : ℝ) (m : ℕ) : ℝ :=
  ∑ ps ∈ primePrefixes s a b m, (1 : ℝ) / ps.prod

theorem primePrefixMass_mono {s a a' b b' : ℝ} {m : ℕ} (hs : 0 ≤ s) (ha : a' ≤ a) (hb : b ≤ b') :
    primePrefixMass s a b m ≤ primePrefixMass s a' b' m := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
  intro ps hps
  obtain ⟨hlen, hdec, hmem⟩ := mem_primePrefixes.mp hps
  exact mem_primePrefixes.mpr ⟨hlen, hdec, fun p hp ↦ primeBox_mono hs ha hb (hmem p hp)⟩

/-- A family of subboxes listed from high to low contributes its **full product mass**
to the decreasing prefixes. Consecutive boxes may touch: their endpoints are open. -/
theorem prod_primeBoxMass_le_primePrefixMass {s a b : ℝ} {m : ℕ} (l r : Fin m → ℝ)
    (hs : 0 ≤ s) (hsub : ∀ i, a ≤ l i ∧ r i ≤ b) (hsep : ∀ ⦃i j⦄, i < j → r j ≤ l i) :
    (∏ i, primeBoxMass s (l i) (r i)) ≤ primePrefixMass s a b m := by
  rw [← sum_primeBoxLists, primePrefixMass]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
  intro ps hps
  obtain ⟨f, hf, rfl⟩ := mem_primeBoxLists.mp hps
  refine mem_primePrefixes.mpr ⟨List.length_ofFn, List.pairwise_ofFn.mpr ?_,
    List.forall_mem_ofFn_iff.mpr (fun i ↦ primeBox_mono hs (hsub i).1 (hsub i).2 (hf i))⟩
  intro i j hij
  have h := (mem_primeBox.mp (hf j)).2.2.trans_le
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hsep hij) hs))
  exact_mod_cast h.trans (mem_primeBox.mp (hf i)).2.1

/-- Uniform lower bound for all decreasing prefixes of length `m ≤ M₀`. Split off `m`
open subboxes of width `η/(M₀+1)` from the top, so the order is automatic. -/
theorem eventually_primePrefixMass_lower {L U η : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    (hη : 0 < η) (M₀ : ℕ) : ∃ c > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ {a b : ℝ},
      L ≤ a → b ≤ U → η ≤ b - a → ∀ m ≤ M₀, c ≤ primePrefixMass s a b m := by
  let w := η / ((M₀ : ℝ) + 1)
  have hw : 0 < w := div_pos hη (by positivity)
  have hfit : ((M₀ : ℝ) + 1) * w = η := by dsimp [w]; field_simp
  obtain ⟨c, hc, H⟩ := eventually_primeBoxMass_prod_lower hL hLU hw M₀
  refine ⟨c, hc, ?_⟩
  filter_upwards [H, eventually_ge_atTop (0 : ℝ)] with s h hs
  intro a b ha hb hab m hm
  let l (i : Fin m) := b - ((i.val : ℝ) + 1) * w
  let r (i : Fin m) := b - (i.val : ℝ) * w
  have hsub (i : Fin m) : a ≤ l i ∧ r i ≤ b := by
    have hi : (i.val : ℝ) ≤ M₀ := by exact_mod_cast i.isLt.le.trans hm
    have hi' : ((i.val : ℝ) + 1) * w ≤ η := by rw [← hfit]; gcongr
    exact ⟨by dsimp [l]; linarith only [hi', hab],
      sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hw.le)⟩
  have hsep ⦃i j : Fin m⦄ (hij : i < j) : r j ≤ l i := by
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_right _ hw.le
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  apply (h m hm l r (fun i ↦ ⟨ha.trans (hsub i).1, (hsub i).2.trans hb,
    by dsimp only [r, l]; linarith⟩)).trans
  exact prod_primeBoxMass_le_primePrefixMass l r hs hsub hsep

/-- The moving-base bulk prefix bound for `a ∈ [0.8,0.95]`. The positive constant
and the scale cutoff depend only on `δ` and `M₀`, not on `s`, `a`, or `m`. -/
theorem eventually_movingPrimePrefixMass_lower {δ : ℝ} (hδ : 0 < δ) (M₀ : ℕ) :
    ∃ c > (0 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ a ∈ Set.Icc (4 / 5 : ℝ) (19 / 20),
      ∀ m ≤ M₀, c ≤ primePrefixMass s (a - δ) (a + δ) m := by
  obtain ⟨c, hc, H⟩ := eventually_primePrefixMass_lower (U := 19 / 20 + δ) (by norm_num : (0 : ℝ) < 4 / 5)
    (by linarith) hδ M₀
  refine ⟨c, hc, ?_⟩
  filter_upwards [H, eventually_ge_atTop (0 : ℝ)] with s h hs
  intro a ha m hm
  exact (h ha.1 (add_le_add_left ha.2 _) (by linarith) m hm).trans
    (primePrefixMass_mono hs (by linarith) le_rfl)

end Pass31
