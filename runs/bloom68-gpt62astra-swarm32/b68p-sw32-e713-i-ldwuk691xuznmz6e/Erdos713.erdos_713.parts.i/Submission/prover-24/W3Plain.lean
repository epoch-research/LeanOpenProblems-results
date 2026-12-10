import Submission.W3Base

/-! # Counting paths that fail a plain condition -/

namespace Erdos713.W3

open Finset Erdos713.W3.Path
open scoped Classical

variable {X : Type*} [Fintype X]

private theorem sum_cnt_comm (P : X → X → Prop) :
    (∑ x, cnt (P x)) = ∑ a, cnt (fun x => P x a) := by
  classical
  simp only [cnt, card_filter]
  rw [sum_comm]

private theorem cnt_comp_perm (σ : Equiv.Perm X) (P : X → Prop) :
    cnt (fun x => P (σ x)) = cnt P := by
  classical
  simp only [cnt, card_filter]
  exact Equiv.sum_comp σ (fun y => if P y then 1 else 0)

private theorem cnt_const (p : Prop) [Decidable p] :
    cnt (fun _ : X => p) = if p then Fintype.card X else 0 := by
  classical
  by_cases h : p <;> simp [cnt, h]

private theorem cnt_mem (S : Finset X) : cnt (fun x => x ∈ S) = S.card := by
  classical
  simp [cnt]

/-- The failure set of a conjunction is the union of its two failure sets. -/
private theorem cnt_not_and (P Q : X → Prop) :
    cnt (fun x => ¬ (P x ∧ Q x)) ≤ cnt (fun x => ¬ P x) + cnt (fun x => ¬ Q x) := by
  classical
  simp only [cnt, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

/-- The three label collisions, six flags and nine excluded-set tests are bounded
by their marginals, without any independence or Latin hypothesis. -/
theorem count_not_plain (f : X → Equiv.Perm X) (ok : X → X → Prop) (U V W : Finset X) :
    (∑ d : X, ∑ e : X, ∑ x : X, cnt (fun a : X => ¬ plain f ok U V W d e x a)) ≤
      6 * Fintype.card X ^ 2 * miss ok +
      (3 + 3 * U.card + 3 * V.card + 3 * W.card) * Fintype.card X ^ 3 := by
  classical
  have hflag (t : X) (σ : Equiv.Perm X) :
      cnt (fun x => ¬ ok t (σ x)) = cnt (fun x => ¬ ok t x) :=
    cnt_comp_perm σ (fun y => ¬ ok t y)
  have hset (S : Finset X) (σ : Equiv.Perm X) : cnt (fun x => σ x ∈ S) = S.card :=
    (cnt_comp_perm σ (fun y => y ∈ S)).trans (cnt_mem S)
  let q := Fintype.card X
  let m (t : X) := cnt (fun x => ¬ ok t x)
  let coll (s t : X) := if s = t then q else 0
  let blocked (t : X) := if t ∈ W then q else 0
  have hmiss : (∑ t, m t) = miss ok := sum_cnt_comm (fun t x => ¬ ok t x)
  have hW : (∑ t, blocked t) = W.card * q := by simp [blocked]
  -- With d, e, a fixed, a failed label test costs all q choices of x.
  -- The six flags use labels a, d, e with multiplicities 1, 2, 3.
  let bound (d e a : X) := coll a d + coll a e + coll d e + m a + 2 * m d + 3 * m e +
    3 * U.card + 3 * V.card + blocked a + blocked d + blocked e
  have hfiber (d e a : X) : cnt (fun x => ¬ plain f ok U V W d e x a) ≤ bound d e a := by
    unfold plain
    repeat' grw [cnt_not_and]
    dsimp only [bound, coll, blocked, m, q]
    -- Every coordinate involving x is a permutation of x for these fixed labels.
    simp only [x1, x2, y0, y1, y2, ← Equiv.trans_apply, not_not, hflag, hset, cnt_mem, cnt_const]
    exact le_of_eq (by ring)
  -- Sum in x first; each flag leaves two freely summed labels.
  calc
    _ = ∑ d : X, ∑ e : X, ∑ a : X, cnt (fun x => ¬ plain f ok U V W d e x a) :=
      sum_congr rfl fun d _ => sum_congr rfl fun e _ =>
        sum_cnt_comm (fun x a => ¬ plain f ok U V W d e x a)
    _ ≤ ∑ d : X, ∑ e : X, ∑ a : X, bound d e a :=
      sum_le_sum fun d _ => sum_le_sum fun e _ => sum_le_sum fun a _ => hfiber d e a
    _ = _ := by
      simp only [bound, coll, sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, ← mul_sum,
        Fintype.sum_ite_eq, Fintype.sum_ite_eq', hW, hmiss]
      dsimp only [q]
      ring

end Erdos713.W3
