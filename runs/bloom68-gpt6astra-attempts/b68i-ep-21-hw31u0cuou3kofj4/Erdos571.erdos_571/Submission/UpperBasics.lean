import Submission.AnchoredUpperTools
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Shared upper-bound notation and the fully quantified regularization interface. -/
open scoped BigOperators
open SimpleGraph Finset Filter Asymptotics
namespace AnchoredUpper
set_option maxHeartbeats 800000

/-- The ordinary extremal upper-bound notation used by the closure. -/
def Upper {V : Type*} (H : SimpleGraph V) (p : ℝ) : Prop :=
  IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ)^p)

lemma extremal_zero {V : Type*} (H : SimpleGraph V) : extremalNumber 0 H = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← Fintype.card_fin 0,extremalNumber_le_iff]
  intro G _ _
  have h := G.card_edgeFinset_le_card_choose_two
  simpa using h

/-- Finitely many small orders can be absorbed into the constant. The value
at zero is checked separately, so the statement includes every natural order. -/
theorem uniform_bound_of_upper {V : Type*} (H : SimpleGraph V) (p : ℝ) (hp : 0 ≤ p)
    (h : Upper H p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ)^p := by
  obtain ⟨C,hC,hbound⟩ := h.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound.bound
  let M : ℝ := ∑ i ∈ range N, (extremalNumber i H : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨C+M,hC.trans_le (le_add_of_nonneg_right hM),?_⟩
  intro n
  by_cases hn : N ≤ n
  · have hh := hN n hn
    simp only [Real.norm_eq_abs,abs_of_nonneg (show (0 : ℝ) ≤ extremalNumber n H by positivity),abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM) (Real.rpow_nonneg (by positivity) _))
  · by_cases hz : n = 0
    · subst n; rw [extremal_zero]; simp only [Nat.cast_zero]; positivity
    have hnpos : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hrpow : 1 ≤ (n : ℝ)^p := by
      simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hnpos hp
    have hs : (extremalNumber n H : ℝ) ≤ M :=
      Finset.single_le_sum (s := range N) (f := fun i : ℕ => (extremalNumber i H : ℝ))
        (fun i _ => Nat.cast_nonneg _) (mem_range.mpr (by omega : n < N))
    calc
      _ ≤ M := hs
      _ ≤ C+M := le_add_of_nonneg_left hC.le
      _ ≤ (C+M) * (n : ℝ)^p := le_mul_of_one_le_right (by positivity) hrpow

universe v

/-- Almost-regular-to-arbitrary-host conversion interface. A regularization
proof supplies this proposition; it is never introduced as an axiom. Hosts
here have the universe needed for ordinary extremal numbers. -/
def UpperConversion : Prop :=
  ∀ (V : Type v) [Fintype V] (H : SimpleGraph V) (p : ℝ), 1 < p →
    (∀ K : ℝ, 0 < K → ∃ A : ℝ, ∃ d₀ : ℕ, 0 < A ∧ 0 < d₀ ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
        (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d →
        (∀ v, d ≤ G.degree v) → (∀ v, (G.degree v : ℝ) ≤ K*d) → H.Free G →
        (d : ℝ)^p ≤ A * Fintype.card W) → Upper H (1+1/p)


end AnchoredUpper
