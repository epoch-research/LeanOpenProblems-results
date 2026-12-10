import Submission.PackBasic
import Submission.SelectParams

/-! # The bounded order potential for the two recursions -/
namespace EG184
open SimpleGraph
universe u

/-- The order weight is bounded but increases at each dyadic rank. -/
def orderWeight (n : ℕ) : ℚ := 2 - (selectorEll n : ℚ)⁻¹

def orderPotential (n : ℕ) : ℚ := (n : ℚ) * orderWeight n

lemma one_le_orderWeight (n : ℕ) : 1 ≤ orderWeight n := by
  have hn : 1 ≤ selectorEll n := Nat.succ_le_succ (Nat.zero_le _)
  have hn' : (1 : ℚ) ≤ selectorEll n := by exact_mod_cast hn
  have hi := (inv_le_one₀ (lt_of_lt_of_le zero_lt_one hn')).mpr hn'
  unfold orderWeight
  linarith

lemma orderWeight_le_two (n : ℕ) : orderWeight n ≤ 2 := by
  dsimp [orderWeight]
  have h : (0 : ℚ) ≤ (selectorEll n : ℚ)⁻¹ := by positivity
  linarith

lemma orderWeight_mono : Monotone orderWeight := by
  intro n m h
  have h' : selectorEll n ≤ selectorEll m := Nat.succ_le_succ (by
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) h))
  have hn : 0 < selectorEll n := Nat.succ_pos _
  exact sub_le_sub_left (inv_anti₀ (by exact_mod_cast hn) (by exact_mod_cast h')) _

lemma le_orderPotential (n : ℕ) : (n : ℚ) ≤ orderPotential n := by
  simpa [orderPotential] using mul_le_mul_of_nonneg_left (one_le_orderWeight n) (Nat.cast_nonneg (α := ℚ) n)

lemma orderPotential_le (n : ℕ) : orderPotential n ≤ 2*(n : ℚ) := by
  simpa [orderPotential, mul_comm] using mul_le_mul_of_nonneg_left (orderWeight_le_two n) (Nat.cast_nonneg (α := ℚ) n)

lemma orderPotential_gap {n l : ℕ} (hl : l ≤ n) :
    (n : ℚ) - l ≤ orderPotential n - orderPotential l := by
  have h := mul_le_mul_of_nonneg_left (orderWeight_mono hl) (Nat.cast_nonneg (α := ℚ) l)
  have h' := mul_le_mul_of_nonneg_left (one_le_orderWeight n) (sub_nonneg.mpr (show (l : ℚ) ≤ n by exact_mod_cast hl))
  unfold orderPotential
  linarith only [h, h', sub_mul ((n : ℚ)) l (orderWeight n)]

open scoped Classical in
/-- The induction conclusion on one physical graph. -/
def Within (C : ℚ) {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, Packs G.edgeFinset k ∧ (k : ℚ) ≤ C * orderPotential (Fintype.card V)

/-- Strong induction in the order, simultaneously over all vertex types in this universe. -/
def Smaller (C : ℚ) (n : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Fintype.card V < n → Within C G

end EG184
