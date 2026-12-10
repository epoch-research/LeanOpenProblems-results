import FormalConjecturesUtil

/-! # A finite lower bound on clean three-walks in a bipartite relation

For a fixed middle flag, the two possible endpoints form a rectangle. We charge flags
incident to a low-degree vertex by vertex, and rejected extensions by their bad pair.
All counts are in `ℕ`; neither vertex type needs to be nonempty.
-/

open Finset
open scoped Classical
noncomputable section

namespace Erdos713.Rough

variable {U V : Type*}

/-- Neighbors on the opposite side. -/
def nb [Fintype V] (R : U → V → Prop) (x : U) : Finset V := univ.filter (R x)

/-- Ordered-pair codegree. -/
def co [Fintype V] (R : U → V → Prop) (x y : U) := #((nb R x) ∩ (nb R y))

/-- Allowed pair of vertices on the same side. -/
def ok [Fintype V] (R : U → V → Prop) (k : ℕ) (x y : U) := x ≠ y ∧ co R x y ≤ k

/-- Wedge mass of rejected ordered pairs (including the diagonal). -/
def bad [Fintype U] [Fintype V] (R : U → V → Prop) (k : ℕ) :=
  ∑ x, ∑ y, if ok R k x y then 0 else co R x y

/-- Clean interior flags `(a,x)` of walks `o-a-x-c`. -/
def path [Fintype U] [Fintype V] (R : U → V → Prop) (k : ℕ) (o : U) (c : V) : Finset (V × U) :=
  univ.filter fun p => R o p.1 ∧ R p.2 p.1 ∧ R p.2 c ∧ ok R k o p.2 ∧ ok (Function.swap R) k p.1 c

/-- Number of flags (incidences) of `R`. -/
def flags [Fintype U] [Fintype V] (R : U → V → Prop) : ℕ := ∑ x, #(nb R x)

/-- Shorthand for the number of flags. -/
abbrev e [Fintype U] [Fintype V] (R : U → V → Prop) : ℕ := flags R

lemma co_comm [Fintype V] (R : U → V → Prop) (x y : U) : co R x y = co R y x := by
  simp only [co, inter_comm (nb R x) (nb R y)]

@[simp] lemma co_self [Fintype V] (R : U → V → Prop) (x : U) : co R x x = #(nb R x) := by
  simp [co]

lemma co_eq_card_filter [Fintype V] (R : U → V → Prop) (x y : U) :
    co R x y = #(univ.filter fun a => R x a ∧ R y a) := by
  unfold co; congr 1; ext a; simp [nb]

lemma ok_comm [Fintype V] (R : U → V → Prop) (k : ℕ) (x y : U) :
    ok R k x y ↔ ok R k y x := by rw [ok, ok, co_comm R x y, ne_comm]

lemma flags_swap [Fintype U] [Fintype V] (R : U → V → Prop) : flags (Function.swap R) = flags R :=
  (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R).symm

/-- Weighted upper tail on *distinct ordered pairs* only. -/
def tailDistinct [Fintype U] [Fintype V] (R : U → V → Prop) (k : ℕ) : ℕ :=
  ∑ x, ∑ y, if x ≠ y ∧ k < co R x y then co R x y else 0

lemma bad_eq_flags_add_tailDistinct [Fintype U] [Fintype V] (R : U → V → Prop) (k : ℕ) :
    bad R k = flags R + tailDistinct R k := by
  unfold bad flags tailDistinct
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have diag : (∑ y, if x = y then co R x x else 0) = #(nb R x) := by simp
  rw [← diag, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst y; simp [ok]
  · by_cases h : k < co R x y
    · simp [ok, hxy, h, not_le.mpr h]
    · simp [ok, hxy, h, le_of_not_gt h]

variable [Fintype U] [Fintype V]

private lemma swap_sum (R : U → V → Prop) (f : U → V → ℕ) :
    ∑ x, ∑ a ∈ nb R x, f x a = ∑ a, ∑ x ∈ nb (Function.swap R) a, f x a :=
  sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow R f

/-- For the middle flag `(x,a)`, the allowed extensions from `a` back to the `U` side. -/
private def ends (R : U → V → Prop) (k : ℕ) (x : U) (a : V) : Finset U :=
  (nb (Function.swap R) a).filter (ok R k x)

private def misses (R : U → V → Prop) (k : ℕ) (x : U) (a : V) : ℕ :=
  #((nb (Function.swap R) a).filter fun y => ¬ok R k x y)

private lemma ends_partition (R : U → V → Prop) (k : ℕ) (x : U) (a : V) :
    #(ends R k x a) + misses R k x a = #(nb (Function.swap R) a) :=
  card_filter_add_card_filter_not (ok R k x)

/-- Summing rejected extensions over middle flags recovers exactly the bad wedge mass. -/
private lemma sum_misses (R : U → V → Prop) (k : ℕ) :
    ∑ x, ∑ a ∈ nb R x, misses R k x a = bad R k := by
  unfold bad
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ a ∈ nb R x, ∑ y, if R y a ∧ ¬ok R k x y then 1 else 0 := by
      refine sum_congr rfl fun a _ => ?_
      simp only [misses, nb, filter_filter, Function.swap, card_filter]
    _ = ∑ y, ∑ a ∈ nb R x, if R y a ∧ ¬ok R k x y then 1 else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun y _ => ?_
      by_cases h : ok R k x y
      · simp [h]
      · simp only [h, not_false_eq_true, and_true, if_false]
        rw [← card_filter, co]; congr 1; ext a; simp [nb]

/-- Count the same clean walks first by their endpoints and then by their middle flag. -/
private lemma count_by_middle (R : U → V → Prop) (k : ℕ) :
    (∑ o, ∑ c, #(path R k o c)) =
      ∑ x, ∑ a ∈ nb R x, #(ends R k x a) * #(ends (Function.swap R) k a x) := by
  let B : (U × V) → (V × U) → Prop := fun oc p => p ∈ path R k oc.1 oc.2
  have above (o : U) (c : V) : univ.bipartiteAbove B (o,c) = path R k o c := by
    ext p; simp [B]
  have below (a : V) (x : U) : univ.bipartiteBelow B (a,x) =
      if R x a then ends R k x a ×ˢ ends (Function.swap R) k a x else ∅ := by
    ext ⟨o,c⟩
    by_cases h : R x a <;>
      simp [B, path, ends, nb, Function.swap, h, ok_comm R k o x, and_comm, and_left_comm,
        and_assoc]
  calc
    _ = ∑ p : U × V, #(univ.bipartiteAbove B p) := by rw [Fintype.sum_prod_type]; simp_rw [above]
    _ = ∑ p : V × U, #(univ.bipartiteBelow B p) := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow B
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      refine sum_congr rfl fun x _ => ?_
      rw [nb, sum_filter]
      refine sum_congr rfl fun a _ => ?_
      rw [below]; split_ifs <;> simp

/-- Threshold penalty paid for each flag incident to an endpoint of degree `n`. -/
private def low (t n : ℕ) := if n < t then t^2 else 0

private lemma low_side (R : U → V → Prop) (t : ℕ) :
    (∑ x, ∑ _a ∈ nb R x, low t #(nb R x)) ≤ Fintype.card U * t^3 := by
  calc
    _ ≤ ∑ _x : U, t^3 := by
      refine sum_le_sum fun x _ => ?_
      by_cases h : #(nb R x) < t
      · calc
          _ = #(nb R x) * t^2 := by simp [low, h]
          _ ≤ t * t^2 := Nat.mul_le_mul_right _ h.le
          _ = t^3 := by ring
      · simp [low, h]
    _ = _ := by simp

private lemma low_pair (t m n : ℕ) : t^2 ≤ m*n + low t m + low t n := by
  by_cases hm : m < t
  · rw [low, if_pos hm]; omega
  by_cases hn : n < t
  · simp only [low, if_neg hm, if_pos hn]; omega
  simpa [low, hm, hn, sq] using Nat.mul_le_mul (Nat.le_of_not_gt hm) (Nat.le_of_not_gt hn)

/-- Missing a row or a column of a rectangle of side lengths at most `d` costs at most `d`. -/
private lemma rect_le {u u' v v' m n d : ℕ} (hu : u + u' = m) (hv : v + v' = n)
    (hm : m ≤ d) (hn : n ≤ d) : m*n ≤ u*v + d*(u'+v') := by
  calc
    m*n = u*v + u'*n + v'*u := by rw [← hu, ← hv]; ring
    _ ≤ u*v + u'*d + v'*d := by gcongr; omega
    _ = _ := by ring

private lemma middle_bound (R : U → V → Prop) (k t d : ℕ)
    (hU : ∀ x, #(nb R x) ≤ d) (hV : ∀ a, #(nb (Function.swap R) a) ≤ d) (x : U) (a : V) :
    t^2 ≤ #(ends R k x a) * #(ends (Function.swap R) k a x) +
      low t #(nb R x) + low t #(nb (Function.swap R) a) +
      d * (misses R k x a + misses (Function.swap R) k a x) := by
  have h₁ := low_pair t #(nb (Function.swap R) a) #(nb R x)
  have h₂ := rect_le (ends_partition R k x a) (ends_partition (Function.swap R) k a x) (hV a) (hU x)
  change #(nb (Function.swap R) a) * #(nb R x) ≤ _ at h₂
  omega

/-- Finite 3-walk count, oriented from `U` to `V`. The threshold error has coefficient one
for each vertex class; bad (including diagonal) wedge masses are charged at most `d` per wedge. -/
theorem path_count (R : U → V → Prop) (k t d : ℕ)
    (hU : ∀ x, #(nb R x) ≤ d) (hV : ∀ a, #(nb (Function.swap R) a) ≤ d) :
    flags R * t^2 ≤ (∑ o, ∑ c, #(path R k o c)) + (Fintype.card U + Fintype.card V) * t^3 +
      d * (bad R k + bad (Function.swap R) k) := by
  let S := Function.swap R
  have lU := low_side R t
  have lV : (∑ x, ∑ a ∈ nb R x, low t #(nb S a)) ≤ Fintype.card V * t^3 :=
    (swap_sum R (fun _ a => low t #(nb S a))).le.trans (low_side S t)
  have mV : (∑ x, ∑ a ∈ nb R x, misses S k a x) = bad S k :=
    (swap_sum R (fun x a => misses S k a x)).trans (sum_misses S k)
  calc
    _ = ∑ x, ∑ _a ∈ nb R x, t^2 := by simp [flags, sum_mul]
    _ ≤ ∑ x, ∑ a ∈ nb R x, (#(ends R k x a) * #(ends S k a x) + low t #(nb R x) +
        low t #(nb S a) + d * (misses R k x a + misses S k a x)) :=
      sum_le_sum fun x _ => sum_le_sum fun a _ => middle_bound R k t d hU hV x a
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum]
      rw [← count_by_middle R k, sum_misses R k, mV, add_mul]
      dsimp only [S] at lV ⊢
      omega

end Erdos713.Rough
