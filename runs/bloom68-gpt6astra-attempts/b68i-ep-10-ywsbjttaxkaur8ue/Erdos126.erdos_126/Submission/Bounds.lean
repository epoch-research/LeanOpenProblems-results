import Submission.PrimeSupport

/-!
# Basic bounds and reductions for the pair-sum prime-support problem

These results do not assert the superlogarithmic conjecture. They establish
existence and uniqueness of its extremal function, an elementary quantitative
lower bound, and exact formulations of the remaining uniform growth question.
-/

open Filter

namespace Erdos126Bounds

def count (A : Finset ℕ) : ℕ := (Erdos126PrimeBound.sumsProduct A).primeFactors.card

/-- The defining extremal property, independently of either target theorem. -/
def IsOptimal (f : ℕ → ℕ) : Prop := ∀ n,
    IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ count A} (f n)

noncomputable def minimum (n : ℕ) : ℕ :=
  sInf {m | ∃ A : Finset ℕ, A.card = n ∧ count A = m}

lemma minimum_attained (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ count A = minimum n := by
  apply Nat.sInf_mem (s := {m | ∃ A : Finset ℕ, A.card = n ∧ count A = m})
  exact ⟨count (Finset.range n), Finset.range n, Finset.card_range n, rfl⟩

lemma minimum_isOptimal : IsOptimal minimum := by
  intro n
  constructor
  · intro A hA
    exact Nat.sInf_le ⟨A, hA, rfl⟩
  · intro m hm
    obtain ⟨A, hA, hcount⟩ := minimum_attained n
    rw [← hcount]
    exact hm A hA

lemma optimal_eq_minimum {f : ℕ → ℕ} (hf : IsOptimal f) : f = minimum := by
  funext n
  exact (hf n).unique (minimum_isOptimal n)

lemma exists_unique_optimal : ∃! f : ℕ → ℕ, IsOptimal f :=
  ⟨minimum, minimum_isOptimal, fun _ hf => optimal_eq_minimum hf⟩

lemma optimal_attained {f : ℕ → ℕ} (hf : IsOptimal f) (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ count A = f n := by
  rw [optimal_eq_minimum hf]
  exact minimum_attained n

lemma card_le_pow_count (A : Finset ℕ) : A.card ≤ 2 ^ count A + 1 :=
  Erdos126PrimeBound.card_le_two_pow_primeFactors_add_one A

lemma le_pow_optimal {f : ℕ → ℕ} (hf : IsOptimal f) (n : ℕ) :
    n ≤ 2 ^ f n + 1 := by
  obtain ⟨A, hA, hcount⟩ := optimal_attained hf n
  simpa only [hA, hcount] using card_le_pow_count A

lemma clog_le_optimal {f : ℕ → ℕ} (hf : IsOptimal f) (n : ℕ) :
    Nat.clog 2 (n - 1) ≤ f n := by
  apply (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr
  exact Nat.sub_le_iff_le_add.mpr (le_pow_optimal hf n)

/-- Unboundedness of the extremal function follows from the exponential bound;
    this is weaker than the target quotient divergence. -/
lemma tendsto_optimal_atTop {f : ℕ → ℕ} (hf : IsOptimal f) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro k
  refine ⟨2 ^ k + 2, fun n hn => ?_⟩
  have h := le_pow_optimal hf n
  by_contra hnk
  have hp : 2 ^ f n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma log_bound {f : ℕ → ℕ} (hf : IsOptimal f) {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n : ℝ) - 1) ≤ (f n : ℝ) * Real.log 2 := by
  have h := le_pow_optimal hf n
  have hcast : (n : ℝ) - 1 ≤ (2 : ℝ) ^ f n := by
    have : (n : ℝ) ≤ (2 : ℝ) ^ f n + 1 := by exact_mod_cast h
    linarith
  have hpos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simpa only [Real.log_pow] using Real.log_le_log hpos hcast

lemma log_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < n by omega)

/-- Exact uniform lower-bound formulation of the target limit. -/
lemma divergence_iff_uniform_bound :
    (∀ f : ℕ → ℕ, IsOptimal f →
      Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop) ↔
    ∀ C : ℝ, ∃ N : ℕ, 2 ≤ N ∧ ∀ A : Finset ℕ, N ≤ A.card →
      C * Real.log (A.card : ℝ) ≤ (count A : ℝ) := by
  constructor
  · intro h C
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (h minimum minimum_isOptimal) C
    refine ⟨max N 2, le_max_right _ _, fun A hA => ?_⟩
    have hdiv := hN A.card ((le_max_left _ _).trans hA)
    have hmin := (le_div_iff₀ (log_pos ((le_max_right _ _).trans hA))).mp hdiv
    have hcount : minimum A.card ≤ count A := (minimum_isOptimal A.card).1 A rfl
    exact hmin.trans (by exact_mod_cast hcount)
  · intro h f hf
    rw [tendsto_atTop_atTop]
    intro C
    obtain ⟨N, hN2, hN⟩ := h C
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨A, hA, hcount⟩ := optimal_attained hf n
    apply (le_div_iff₀ (log_pos (hN2.trans hn))).mpr
    have hbound := hN A (by simpa only [hA] using hn)
    simpa only [hA, hcount] using hbound

/-- Exact counterexample-family formulation of the negation. -/
lemma not_divergence_iff_sets :
    (¬ ∀ f : ℕ → ℕ, IsOptimal f →
      Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop) ↔
    ∃ C : ℝ, ∀ N : ℕ, ∃ A : Finset ℕ, max N 2 ≤ A.card ∧
      (count A : ℝ) < C * Real.log (A.card : ℝ) := by
  rw [divergence_iff_uniform_bound]
  push Not
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun N => ?_⟩
    exact hC (max N 2) (le_max_right _ _)
  · rintro ⟨C, hC⟩
    refine ⟨C, fun N _ => ?_⟩
    obtain ⟨A, hA, hcount⟩ := hC N
    exact ⟨A, (le_max_left _ _).trans hA, hcount⟩

end Erdos126Bounds
