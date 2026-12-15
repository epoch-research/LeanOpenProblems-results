import Submission.Exchange

/-!
# Random schedules

An array of independent seeds is read in stages. At a given stage each new
coordinate can choose how to use its seed based on earlier outputs. A product
estimate for tests against such schedules will let us impose conditions on
the choices of the active sets as well as on the values drawn.
-/

noncomputable section
namespace Erdos181
open Law Finset

variable {A B I : Type} [Fintype I] [DecidableEq I]

/-- Each coordinate of a schedule has its own seed, and reads it once. -/
structure Schedule (I A B : Type) where
  empty : B
  act : I → (I → B) → A → B

namespace Schedule

variable (s : Schedule I A B) (d : I → ℕ)

def run (z : I → A) : ℕ → I → B
  | 0 => fun _ ↦ s.empty
  | k + 1 => fun i ↦ if d i = k then s.act i (run z k) (z i) else run z k i

omit [Fintype I] [DecidableEq I] in
lemma run_eq {z z' : I → A} (k : ℕ) (h : ∀ i, d i < k → z i = z' i) :
    s.run d z k = s.run d z' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h₀ := ih (fun i hi ↦ h i (by omega))
    funext i
    simp only [run, h₀]
    by_cases he : d i = k
    · rw [h i (by omega)]
    · simp [he]

omit [Fintype I] [DecidableEq I] in
lemma run_before {k : ℕ} (z : I → A) {i : I} (h : k ≤ d i) : s.run d z k i = s.empty := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [run, if_neg (show d i ≠ k by omega), ih (by omega)]

omit [Fintype I] [DecidableEq I] in
lemma run_after {k : ℕ} (z : I → A) {i : I} (h : d i < k) :
    s.run d z k i = s.act i (s.run d z (d i)) (z i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [run]
    by_cases e : d i = k
    · rw [if_pos e, e]
    · rw [if_neg e, ih (by omega)]

variable [Fintype A]

lemma next_stage (p : I → Law A) (test : I → (I → B) → B → Prop)
    (cost : I → ℝ)
    (ht : ∀ i b, (p i).P (fun a ↦ test i b (s.act i b a)) ≤ cost i)
    (k : ℕ) (b : I → B) :
    (pi p).P (fun z ↦ ∀ i, d i = k → test i b (s.act i b (z i))) ≤
      ∏ i, if d i = k then cost i else 1 := by
  let g (i : I) (a : A) := ind (d i = k → test i b (s.act i b a))
  unfold P
  have he (z : I → A) : ind (∀ i, d i = k → test i b (s.act i b (z i))) =
      ∏ i, g i (z i) := by simp only [g, prod_ind, mem_univ, true_implies]
  simp only [he, E_prod]
  apply prod_le_prod
  · exact fun _ _ ↦ E_nonneg fun _ ↦ ind_nonneg _
  · intro i _
    by_cases hi : d i = k
    · simp only [g, hi, true_implies, ↓reduceIte]
      exact ht i b
    · simp [g, hi]

/-- The probability of passing tests at all coordinates is at most the
product of the individual stage bounds. -/
lemma tests (p : I → Law A) (test : I → (I → B) → B → Prop)
    (cost : I → ℝ) (hc : ∀ i, 0 ≤ cost i)
    (ht : ∀ i b, (p i).P (fun a ↦ test i b (s.act i b a)) ≤ cost i)
    (k : ℕ) :
    (pi p).P (fun z ↦ ∀ i, d i < k → test i (s.run d z (d i)) (s.run d z k i)) ≤
      ∏ i, if d i < k then cost i else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let C := Cut.coord p (univ.filter fun i ↦ d i < k)
    let E (z : I → A) := ∀ i, d i < k → test i (s.run d z (d i)) (s.run d z k i)
    let F (z : I → A) := ∀ i, d i < k+1 → test i (s.run d z (d i)) (s.run d z (k+1) i)
    let u (i) : ℝ := if d i = k then cost i else 1
    have hu : 0 ≤ ∏ i, u i := prod_nonneg fun i _ ↦ by unfold u; split; exact hc i; norm_num
    have ha (x : I → A) : (pi p).P (fun y ↦ F (C.take x y)) ≤ ind (E x) * ∏ i, u i := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (s.next_stage d p test cost ht k (s.run d x k)) (ind_nonneg (E x)))
      unfold P
      rw [← E_mul']
      apply E_le
      intro y
      rw [← ind_mul]
      apply ind_le
      intro h
      have he (l : ℕ) (hl : l ≤ k) : s.run d (C.take x y) l = s.run d x l :=
        s.run_eq d _ (fun i hi ↦ by simp [C,hi.trans_le hl])
      constructor
      · intro i hi
        have hh := h i (by omega)
        simp only [run, if_neg hi.ne, he (d i) hi.le, he k le_rfl] at hh
        exact hh
      · intro i hi
        have hh := h i (by omega)
        simp only [run, hi, he k le_rfl] at hh
        simpa [C,hi] using hh
    change (pi p).E (fun x ↦ ind (F x)) ≤ _
    rw [← C.taken]
    refine (E_le ha).trans ?_
    rw [E_mul]
    exact (mul_le_mul_of_nonneg_right ih hu).trans_eq (by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      unfold u
      split_ifs <;> first | omega | simp)

variable {J : Type} [Fintype J]

/-- The schedules may also be chosen coordinate-by-coordinate, using a
preliminary round of independent samples. -/
def vary (start : B) (f : I → J → (I → B) → A → B) (x : I → J) : Schedule I A B where
  empty := start
  act i := f i (x i)

lemma tests_random (start : B) (f : I → J → (I → B) → A → B)
    (q : I → Law J) (r : I → J → ℕ) (pct : I → Law A)
    (test : I → J → (I → B) → B → Prop) (cost : I → J → ℝ)
    (hc : ∀ i j, 0 ≤ cost i j)
    (ht : ∀ i j b, (pct i).P (fun a ↦ test i j b (f i j b a)) ≤ cost i j)
    (k : ℕ) (hk : ∀ i j, r i j < k) :
    ((pi q).pair (pi pct)).P (fun w ↦ let d := fun i ↦ r i (w.1 i)
        let g := (vary start f w.1).run d w.2
        ∀ i, test i (w.1 i) (g (d i)) (g k i)) ≤
      ∏ i, (q i).E (cost i) := by
  rw [P_pair, ← E_prod]
  apply E_le
  intro x
  simpa only [hk, true_implies, ↓reduceIte] using
    (vary start f x).tests (fun i ↦ r i (x i)) pct (fun i ↦ test i (x i))
      (fun i ↦ cost i (x i)) (fun i ↦ hc _ _) (fun i ↦ ht i (x i)) k

end Schedule
end Erdos181
