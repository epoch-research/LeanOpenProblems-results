import Submission.SlowBudget

/-! # From subpower exclusions on subsequences to a uniform power saving

The tests, admissibility, and exceptional predicate can all depend on the height.
No global quantitative rate in any intermediary loss is required. -/
noncomputable section
namespace Erdos773.PowerGap
open Filter

/-- An arbitrarily slowly growing cutoff is enough: the reciprocal of the diagonal exponent
is the subsequence *index*, not its height. -/
theorem diagSlow {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    Slow N (fun k ↦ (N k : ℝ)^(1/((k:ℝ)+1))) := by
  have hn' := hn.eventually_ge_atTop 1
  constructor
  · filter_upwards [hn'] with k hk
    exact Real.one_le_rpow (by exact_mod_cast hk) (by positivity)
  · intro e he
    filter_upwards [hn', eventually_ge_atTop ⌈1/e⌉₊] with k hk ht
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
    rw [div_le_iff₀ (by positivity)]
    have hb : 1/e ≤ (k:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ht)
    have ht' := (div_le_iff₀ he).mp hb; linarith

/-- Construct a strictly increasing sequence of actual counter-witnesses whenever the
strict forbidden tests have no eventual uniform power bound. -/
theorem extract_bad {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) {X : ℕ → Type*}
    {bad : (k : ℕ) → X k → Prop} {height : (k : ℕ) → X k → ℝ}
    (h : ¬∃ σ : ℝ, 0<σ ∧ ∀ᶠ k in atTop, ∀ x, bad k x → height k x < (N k:ℝ)^(-σ)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ D : ℕ → ℝ, Slow (N ∘ s) D ∧
      ∃ x : (i : ℕ) → X (s i), ∀ i, 1 ≤ D i ∧ bad (s i) (x i) ∧ 1/D i ≤ height (s i) (x i) := by
  classical
  push Not at h
  have hh (i m : ℕ) : ∃ k ≥ m, 1 ≤ N k ∧ ∃ x, bad k x ∧ (N k:ℝ)^(-(1/((i:ℝ)+1))) ≤ height k x := by
    exact frequently_atTop.mp ((h _ (show 0<1/((i:ℝ)+1) by positivity)).and_eventually
      (hn.eventually_ge_atTop 1) |>.mono (fun _ h' ↦ ⟨h'.2,h'.1⟩)) m
  choose u hu hn' a ha hw using hh
  let s : ℕ → ℕ := Nat.rec (u 0 0) (fun i t ↦ u (i+1) (t+1))
  have hs : StrictMono s := strictMono_nat_of_lt_succ (fun i ↦ hu (i+1) (s i+1))
  let x (i : ℕ) : X (s i) := match i with | 0 => a 0 0 | t+1 => a (t+1) (s t+1)
  let D (i : ℕ) := ((N (s i)):ℝ)^(1/((i:ℝ)+1))
  refine ⟨s,hs,D,diagSlow (hn.comp hs.tendsto_atTop),x,?_⟩
  intro i
  have hparam (j k) (hsame : s j = u j k) : 1≤D j := by
    unfold D; rw [hsame]; exact Real.one_le_rpow (by exact_mod_cast hn' j k) (by positivity)
  have hlow (j) : 1/D j = (N (s j):ℝ)^(-(1/((j:ℝ)+1))) := by simp [D,Real.rpow_neg]
  rw [hlow]
  cases i with
  | zero => exact ⟨hparam 0 0 rfl,ha 0 0,hw 0 0⟩
  | succ j => exact ⟨hparam (j+1) (s j+1) rfl,ha (j+1) (s j+1),hw (j+1) (s j+1)⟩

/-- Eliminate any *single* sequence of tests with an arbitrary slow loss. Yields one fixed
positive saving exponent uniformly over *all* sufficiently high (possibly uncountable) tests. -/
theorem of_slow {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) {X : ℕ → Type*}
    {bad : (k : ℕ) → X k → Prop} {height : (k : ℕ) → X k → ℝ}
    (h : ∀ (s : ℕ → ℕ), StrictMono s → ∀ (D : ℕ → ℝ), Slow (N ∘ s) D →
        ∀ (x : (i : ℕ) → X (s i)), (∀ i, bad (s i) (x i)) →
        (∀ i, 1 ≤ D i) → (∀ i, 1/D i ≤ height (s i) (x i)) → False) :
    ∃ σ : ℝ, 0<σ ∧ ∀ᶠ k in atTop, ∀ x, bad k x → height k x < (N k:ℝ)^(-σ) := by
  by_contra hn'
  obtain ⟨s,hs,D,hD,x,H⟩ := extract_bad hn hn'
  exact h s hs D hD x (fun i ↦ (H i).2.1) (fun i ↦ (H i).1) (fun i ↦ (H i).2.2)

/-- Two possibly different slow budgets for the denominator and the scaled residual.
The output predicate is definitionally `Erdos773.Weyl.Major (N k) j s θ` from f331. -/
theorem major_of_approx {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) {Q E : ℕ → ℝ}
    (hq : Slow N Q) (he : Slow N E) {s : ℝ} (hs : 0<s) :
    ∀ᶠ k in atTop, ∀ (j : ℕ) (θ : ℝ),
      (∃ d : ℕ, 0<d ∧ (d:ℝ)≤Q k ∧ ∃ z : ℤ, |(d:ℝ)*θ-z| ≤ E k/(N k : ℝ)^j) →
        ∃ p : ℤ, ∃ q : ℕ, 0<q ∧ (q:ℝ) ≤ (N k : ℝ)^s ∧ |θ-(p:ℝ)/q|≤(N k:ℝ)^(-(j:ℝ)+s) := by
  filter_upwards [hn.eventually_ge_atTop 1,hq.bound hs,he.bound hs] with k hk hqk hek
  rintro j θ ⟨d,hd,hdq,z,hz⟩; refine ⟨z,d,hd,hdq.trans hqk,?_⟩
  have hdn : (1:ℝ)≤d := by exact_mod_cast hd
  have hdp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have hn' : (0:ℝ)<N k := by exact_mod_cast hk
  rw [show -(j:ℝ)+s = s-j by ring, Real.rpow_sub hn',Real.rpow_natCast]
  calc
    _ = |(d:ℝ)*θ-z|/(d:ℝ) := by rw [← abs_of_pos hdp, ← abs_div, abs_of_pos hdp]; congr 1; field_simp
    _ ≤ _ := (div_le_self (abs_nonneg _) hdn).trans (hz.trans (div_le_div_of_nonneg_right hek (by positivity)))

/-- Silently ceiling a real loss costs only an eventual factor two. -/
theorem ceilSlow {N : ℕ→ℕ} (hn : Tendsto N atTop atTop) {B : ℕ→ℝ} (hB : Slow N B) :
    Slow N (fun k ↦ (⌈B k⌉₊:ℝ)) := by
  apply ((Slow.const hn (by norm_num : (1:ℝ) ≤ 2)).mul hB).of_le
  · filter_upwards [hB.one_le] with k hk using hk.trans (Nat.le_ceil _)
  · filter_upwards [hB.one_le] with k hk
    exact (Nat.ceil_lt_add_one (zero_lt_one.trans_le hk).le).le.trans (by linarith)

end Erdos773.PowerGap
