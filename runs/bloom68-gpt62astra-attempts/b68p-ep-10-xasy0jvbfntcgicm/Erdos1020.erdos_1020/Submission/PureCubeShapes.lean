import Submission.PureCubeModel

/-! Cover the feasible downsets of a tail cube by a short list of upper masks.
At a fork the three named tails cannot all belong to the downset. Each child
deletes the up-cone of one of the three. This certifies inclusion, not just a
bound on the cardinality of the original downset. -/
namespace Erdos1020.Blocks.Cube.Pure
open Mixed Finset

def distinctCols {n : ℕ} (a b c : Fin n → Fin 4) : Prop :=
  ∀ j, a j ≠ b j ∧ a j ≠ c j ∧ b j ≠ c j
instance {n : ℕ} (a b c : Fin n → Fin 4) : Decidable (distinctCols a b c) :=
  inferInstanceAs (Decidable (∀ _j, _ ∧ _ ∧ _))

lemma inj_three {n : ℕ} {a b c : Fin n → Fin 4} (h : distinctCols a b c) (j : Fin n) :
    Function.Injective (fun t => (![a,b,c] : Fin 3 → Fin n → Fin 4) t j) := by
  intro t u e; have hh := h j
  fin_cases t <;> fin_cases u <;> simp_all [Ne.symm]

def badTail (a b c : ℕ) : Bool := decide (distinctCols (tail a) (tail b) (tail c) ∧
  ∃ j, tail a j ≠ 0 ∧ tail b j ≠ 0 ∧ tail c j ≠ 0)

lemma omit_tail {G M} (v : Valid G M) (i : Fin 4) {a b c : ℕ} (h : badTail a b c) :
    tail a ∉ M i ∨ tail b ∉ M i ∨ tail c ∉ M i := by
  obtain ⟨hd,j,h₁,h₂,h₃⟩ := of_decide_eq_true h
  by_contra! hm
  obtain ⟨t,ht⟩ := v.minima i ![tail a,tail b,tail c] (by intro t; fin_cases t <;> simp [hm])
    (inj_three hd) j
  fin_cases t <;> simp_all

inductive ShapeTree where
  | leaf (k : ℕ)
  | fork (a b c : ℕ) (l m r : ShapeTree)

def shapeCheck (d : Tables) (caps : ℕ → ℕ) (n : ℕ) : ShapeTree → ℕ → Bool
  | .leaf k, u => k < n && sub u (caps k)
  | .fork a b c l m r, u => a < 64 && b < 64 && c < 64 && badTail a b c &&
    shapeCheck d caps n l (u &&& d.keep a) && shapeCheck d caps n m (u &&& d.keep b) &&
    shapeCheck d caps n r (u &&& d.keep c)

theorem shapeCover {d : Tables} (ok : TablesOK d) {G M} (v : Valid G M) (i : Fin 4)
    {caps : ℕ → ℕ} {n : ℕ} (tree : ShapeTree) {u : ℕ} (hu : Shaped (M i) u)
    (h : shapeCheck d caps n tree u) : ∃ k < n, Shaped (M i) (caps k) := by
  induction tree generalizing u with
  | leaf k =>
    obtain ⟨hk,hs⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨k,of_decide_eq_true hk,fun a ha => sub_has hs (hu a ha)⟩
  | fork a b c l m r il im ir =>
    simp only [shapeCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,ht⟩,hl⟩,hm⟩,hr⟩ := h
    have drop (j : ℕ) (hj : j < 64) (hn : tail j ∉ M i) : Shaped (M i) (u &&& d.keep j) := by
      intro s hs; apply has_and.mpr; refine ⟨hu s hs,?_⟩
      by_contra no
      obtain ⟨_,hh⟩ := ok.keep j (by omega) (tn s) (by have := tn_lt s; omega) no
      exact hn (v.down _ _ hs _ (by simpa using hh))
    rcases omit_tail v i ht with no | no | no
    · exact il (drop a ha no) hl
    · exact im (drop b hb no) hm
    · exact ir (drop c hc no) hr

def maxN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => max (f k) (maxN f k)
lemma le_maxN {f : ℕ → ℕ} {k n : ℕ} (h : k < n) : f k ≤ maxN f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [maxN]; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact le_max_of_le_right (ih h)
    · exact le_max_left ..

end Erdos1020.Blocks.Cube.Pure
