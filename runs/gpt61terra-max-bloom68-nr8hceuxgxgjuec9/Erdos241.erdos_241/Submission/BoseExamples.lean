import Submission.BoseCounting

/-!
# Small explicit sanity check

The set `{1,2,5}` is an integer B₃ set in `[1,7]`; moreover the exact
multiset-counting upper bound proves `f(7,3) = 3`.
-/

open Finset
namespace BoseExamples

lemma one_two_five_br : BoseCounting.IsBr ({1, 2, 5} : Finset ℕ) 3 := by
  intro m n hm hn hmA hnA heq
  obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp hm
  obtain ⟨d, e, f, rfl⟩ := Multiset.card_eq_three.mp hn
  have ha : a = 1 ∨ a = 2 ∨ a = 5 := by simpa using hmA a (by simp)
  have hb : b = 1 ∨ b = 2 ∨ b = 5 := by simpa using hmA b (by simp)
  have hc : c = 1 ∨ c = 2 ∨ c = 5 := by simpa using hmA c (by simp)
  have hd : d = 1 ∨ d = 2 ∨ d = 5 := by simpa using hnA d (by simp)
  have he : e = 1 ∨ e = 2 ∨ e = 5 := by simpa using hnA e (by simp)
  have hf : f = 1 ∨ f = 2 ∨ f = 5 := by simpa using hnA f (by simp)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
  all_goals norm_num [Multiset.sum_cons] at heq
  all_goals decide

lemma f_seven_ge_three : 3 ≤ Erdos241.f 7 3 := by
  classical
  unfold Erdos241.f
  have hcard : ({1, 2, 5} : Finset ℕ).card = 3 := by decide
  rw [← hcard]
  apply Finset.le_sup (b := ({1, 2, 5} : Finset ℕ))
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    decide
  · exact one_two_five_br

lemma f_seven_le_three : Erdos241.f 7 3 ≤ 3 := by
  by_contra h
  have h4 : 4 ≤ Erdos241.f 7 3 := by omega
  have hchoose : Nat.choose 6 3 ≤ Nat.choose (Erdos241.f 7 3 + 3 - 1) 3 := by
    apply Nat.choose_le_choose
    omega
  have hbound := BoseCounting.f_choose_bound_tight 7 3
  norm_num [Nat.choose] at hchoose hbound
  omega

theorem f_seven_eq_three : Erdos241.f 7 3 = 3 :=
  Nat.le_antisymm f_seven_le_three f_seven_ge_three

#print axioms one_two_five_br
#print axioms f_seven_eq_three
end BoseExamples
