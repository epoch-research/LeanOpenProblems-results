import Submission.PositiveGap.Medium

/-!
# An unconditional positive finite normalized prime-gap limit

The sieve mass bounds short pairs, while the theta prime number theorem and
finite telescoping show that a positive proportion of gaps are neither too
short nor too long.  Compactness then extracts a positive finite limit.
-/

open Filter Real Finset Set
open scoped Topology BigOperators
set_option maxHeartbeats 10000000

namespace PositiveGap.Final

open PositiveGap.Sieve PositiveGap.Counting PositiveGap.Primes PositiveGap.Medium
open GPY.Bridge GPY.MomentComponents

/-- An explicit strictly positive constant derived from the fixed sieve
weight. -/
noncomputable def delta : ℝ := eta / 16

theorem delta_pos : 0 < delta := by
  unfold delta
  positivity [eta_pos]

/-- The index-normalized gap, in the precise normalization of the spec. -/
noncomputable def normalized (i : ℕ) : ℝ := (primeGap i : ℝ) / Real.log (i : ℝ)

/-- Good indices have a positive lower bound, a compact upper bound, and a
sharper upper bound which converges to 2. -/
noncomputable def Good (i : ℕ) : Prop :=
  delta ≤ normalized i ∧ normalized i ≤ 4 ∧
    normalized i ≤ 2 * (Real.log (Nat.nth Nat.Prime i) / Real.log (i : ℝ))

/-- Medium gaps occur cofinally with the precise index normalization. -/
theorem good_cofinal : ∀ N : ℕ, ∃ i ≥ N, Good i := by
  intro N
  have hratio := Erdos5BoundsLogNorm.log_prime_over_log_index.eventually
    (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 hratio
  let J := max N (max R 2)
  let pJ := Nat.nth Nat.Prime J
  have hwindow := (tendsto_window_ratio eta eta_pos).eventually
    (Ioi_mem_nhds (show eta / 2 < eta by linarith [eta_pos]))
  have hmedium := eventually_many_medium
  have hex : ∃ X : ℕ, pJ ≤ X ∧ 2 ≤ X ∧
      eta / 2 < (window eta X : ℝ) / Real.log (X : ℝ) ∧
      (1 / 8 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
        ((mediumIndices X (window eta X)).card : ℝ) := by
    have hevent : ∀ᶠ X : ℕ in atTop, pJ ≤ X ∧ 2 ≤ X ∧
        eta / 2 < (window eta X : ℝ) / Real.log (X : ℝ) ∧
        (1 / 8 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
          ((mediumIndices X (window eta X)).card : ℝ) := by
      filter_upwards [eventually_ge_atTop pJ, eventually_ge_atTop 2, hwindow, hmedium]
        with X hJ hX hW hM
      exact ⟨hJ, hX, hW, hM⟩
    exact hevent.exists
  obtain ⟨X, hXJ, hX2, hW, hM⟩ := hex
  let L : ℝ := Real.log (X : ℝ)
  let H := window eta X
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hMpos : (0 : ℝ) < ((mediumIndices X H).card : ℝ) := by
    have hsmall : (0 : ℝ) < (1 / 8 : ℝ) * (X : ℝ) / L := by positivity
    exact hsmall.trans_le hM
  have hMnat : 0 < (mediumIndices X H).card := by exact_mod_cast hMpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hMnat
  have hi' := Finset.mem_filter.mp hi
  have hibounds := candidates_bounds hi'.1
  have hJi : J ≤ i := by
    have hprime : Nat.nth Nat.Prime J ≤ Nat.nth Nat.Prime i := by
      dsimp [pJ] at hXJ
      omega
    exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).1 hprime
  have hNi : N ≤ i := (le_max_left _ _).trans hJi
  have hRi : R ≤ i := (le_trans (le_max_left R 2) (le_max_right N _)).trans hJi
  have hi2 : 2 ≤ i := (le_trans (le_max_right R 2) (le_max_right N _)).trans hJi
  have hlogi : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
  have hp : (0 : ℝ) < Nat.nth Nat.Prime i := by exact_mod_cast (Nat.prime_nth_prime i).pos
  have hpi : i ≤ Nat.nth Nat.Prime i := by have := Nat.add_two_le_nth_prime i; omega
  have hpupper : Nat.nth Nat.Prime i ≤ 2 * X := by
    have hinc := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show i < i + 1 by omega)
    change Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) at hinc
    omega
  have hpX : (X : ℝ) ≤ Nat.nth Nat.Prime i := by exact_mod_cast (show X ≤ Nat.nth Nat.Prime i by omega)
  have hp2X : (Nat.nth Nat.Prime i : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hpupper
  have hlogX_p : L ≤ Real.log (Nat.nth Nat.Prime i) := Real.log_le_log hx hpX
  have hlogi_p : Real.log (i : ℝ) ≤ Real.log (Nat.nth Nat.Prime i) :=
    Real.log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hpi)
  have hlog2_le : Real.log (2 : ℝ) ≤ L :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
  have hlog_2X : Real.log (2 * (X : ℝ)) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hx)]
    linarith
  have hlogp2 : Real.log (Nat.nth Nat.Prime i) ≤ 2 * L := by
    exact (Real.log_le_log hp hp2X).trans hlog_2X
  have hlogi2 : Real.log (i : ℝ) ≤ 2 * L := hlogi_p.trans hlogp2
  have hratioi : Real.log (Nat.nth Nat.Prime i) < 2 * Real.log (i : ℝ) := by
    have hr := hR i hRi
    exact (div_lt_iff₀ hlogi).1 hr
  have hW' : (eta / 2) * L < (H : ℝ) := (lt_div_iff₀ hL).1 hW
  have hgapshort : (H : ℝ) < 2 * (primeGap i : ℝ) := by exact_mod_cast hi'.2.1
  have hgaplarge : (primeGap i : ℝ) ≤ 2 * L := hi'.2.2
  have hlower : delta ≤ normalized i := by
    unfold normalized
    apply (le_div_iff₀ hlogi).2
    have hh := mul_le_mul_of_nonneg_left hlogi2 (show 0 ≤ delta from delta_pos.le)
    unfold delta at hh ⊢
    nlinarith
  have hupper : normalized i ≤ 4 := by
    unfold normalized
    apply (div_le_iff₀ hlogi).2
    linarith
  have hsharp : normalized i ≤ 2 * (Real.log (Nat.nth Nat.Prime i) / Real.log (i : ℝ)) := by
    unfold normalized
    have hh := div_le_div_of_nonneg_right (hgaplarge.trans (show 2 * L ≤ 2 * Real.log (Nat.nth Nat.Prime i) by linarith)) hlogi.le
    simpa only [mul_div_assoc] using hh
  exact ⟨i, hNi, hlower, hupper, hsharp⟩

/-- A genuine positive finite limit point of consecutive-prime gaps in the
index normalization, with the explicit upper bound 2. -/
theorem exists_positive_limit :
    ∃ C : ℝ, delta ≤ C ∧ C ≤ 2 ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => (primeGap (n i) : ℝ) / Real.log (n i : ℝ)) atTop (𝓝 C) := by
  classical
  have hinf : (Set.ofPred Good).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨i, hiN, hgood⟩ := good_cofinal (N + 1)
    exact ⟨i, hgood, by omega⟩
  let e : ℕ → ℕ := Nat.nth Good
  have he : StrictMono e := Nat.nth_strictMono hinf
  have hegood : ∀ i, Good (e i) := Nat.nth_mem_of_infinite hinf
  have hcompact : ∀ i, normalized (e i) ∈ Set.Icc delta 4 := by
    intro i
    exact ⟨(hegood i).1, (hegood i).2.1⟩
  obtain ⟨C, hC, s, hs, hlim⟩ := isCompact_Icc.tendsto_subseq hcompact
  let n : ℕ → ℕ := e ∘ s
  have hn : StrictMono n := he.comp hs
  have hlim' : Tendsto (fun i => normalized (n i)) atTop (𝓝 C) := by
    simpa only [Function.comp_def, n] using hlim
  have hratio : Tendsto (fun i =>
      2 * (Real.log (Nat.nth Nat.Prime (n i)) / Real.log (n i : ℝ))) atTop (𝓝 (2 : ℝ)) := by
    simpa using (Erdos5BoundsLogNorm.log_prime_over_log_index.comp hn.tendsto_atTop).const_mul 2
  have hbound : ∀ i, normalized (n i) ≤
      2 * (Real.log (Nat.nth Nat.Prime (n i)) / Real.log (n i : ℝ)) := by
    intro i
    exact (hegood (s i)).2.2
  have hC2 : C ≤ 2 := le_of_tendsto_of_tendsto hlim' hratio (Filter.Eventually.of_forall hbound)
  refine ⟨C, hC.1, hC2, n, hn, ?_⟩
  simpa only [normalized] using hlim'

/-- The same result with the exact definition used in the specification. -/
theorem exists_positive_limit_spec :
    ∃ C : ℝ, 0 < C ∧ C ≤ 2 ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 C) := by
  obtain ⟨C, hC, hC2, n, hn, hlim⟩ := exists_positive_limit
  refine ⟨C, delta_pos.trans_le hC, hC2, n, hn, ?_⟩
  simpa only [Erdos5.normalizedGap] using hlim

#print axioms good_cofinal
#print axioms exists_positive_limit
#print axioms exists_positive_limit_spec
end PositiveGap.Final
