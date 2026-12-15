import Mathlib

/-!
# Three-way packing for triply well-factorable prime-box weights

A list of bounded nonnegative weights can be packed into three prescribed
capacities if their sum has slack twice the maximum weight.  The theorem is
used with logarithms of prime-box upper endpoints in
`Research/Erdos821.md`.  This is an elementary finite packing lemma, not an
assertion of any prime-distribution estimate.
-/

namespace Erdos821TriplePacking

/-- Additive load of a list of items. -/
def load {α : Type*} (w : α → ℝ) (xs : List α) : ℝ := (xs.map w).sum

/-- Greedy prefix cut: the prefix fits, and if a suffix remains, its first
item would overflow the same capacity. -/
theorem exists_prefix_cut {α : Type*} (w : α → ℝ) (xs : List α) (cap : ℝ)
    (hcap : 0 ≤ cap) (hw : ∀ x ∈ xs, 0 ≤ w x) :
    ∃ pre rest : List α, pre ++ rest = xs ∧ load w pre ≤ cap ∧
      (rest = [] ∨ ∃ a tail, rest = a :: tail ∧ cap < load w pre + w a) := by
  induction xs generalizing cap with
  | nil =>
    refine ⟨[], [], by simp, ?_, Or.inl rfl⟩
    simpa [load] using hcap
  | cons a xs ih =>
    have ha0 : 0 ≤ w a := hw a (by simp)
    have hxs : ∀ x ∈ xs, 0 ≤ w x := by
      intro x hx
      exact hw x (by simp [hx])
    by_cases ha : w a ≤ cap
    · obtain ⟨pre, rest, heq, hload, hstop⟩ :=
        ih (cap - w a) (by linarith) hxs
      refine ⟨a :: pre, rest, ?_, ?_, ?_⟩
      · simpa using congrArg (List.cons a) heq
      · change (pre.map w).sum ≤ cap - w a at hload
        simp only [load, List.map_cons, List.sum_cons]
        linarith
      · rcases hstop with hnil | ⟨b, tail, hrest, hfail⟩
        · exact Or.inl hnil
        · right
          refine ⟨b, tail, hrest, ?_⟩
          change cap - w a < (pre.map w).sum + w b at hfail
          simp only [load, List.map_cons, List.sum_cons]
          linarith
    · refine ⟨[], a :: xs, by simp, ?_, ?_⟩
      · simpa [load] using hcap
      · right
        refine ⟨a, xs, rfl, ?_⟩
        simpa [load] using (lt_of_not_ge ha)

/-- A partition into actual sublists, not merely an assignment of total mass.
The factor `2` in the slack accounts for one possible overflow at each of the
first two cuts. -/
theorem three_capacity_partition {α : Type*} (w : α → ℝ) (xs : List α)
    (C cap₁ cap₂ cap₃ : ℝ)
    (hcap₁ : 0 ≤ cap₁) (hcap₂ : 0 ≤ cap₂) (hcap₃ : 0 ≤ cap₃)
    (hw : ∀ x ∈ xs, 0 ≤ w x ∧ w x ≤ C)
    (htotal : load w xs + 2 * C ≤ cap₁ + cap₂ + cap₃) :
    ∃ p₁ p₂ p₃ : List α, p₁ ++ p₂ ++ p₃ = xs ∧
      load w p₁ ≤ cap₁ ∧ load w p₂ ≤ cap₂ ∧ load w p₃ ≤ cap₃ := by
  have hw0 : ∀ x ∈ xs, 0 ≤ w x := fun x hx => (hw x hx).1
  obtain ⟨p₁, r₁, hsplit₁, hp₁, hstop₁⟩ := exists_prefix_cut w xs cap₁ hcap₁ hw0
  have hr₁ : ∀ x ∈ r₁, x ∈ xs := by
    intro x hx
    rw [← hsplit₁]
    exact List.mem_append.mpr (Or.inr hx)
  have hw₁ : ∀ x ∈ r₁, 0 ≤ w x := fun x hx => hw0 x (hr₁ x hx)
  obtain ⟨p₂, p₃, hsplit₂, hp₂, hstop₂⟩ := exists_prefix_cut w r₁ cap₂ hcap₂ hw₁
  have hsplit : p₁ ++ p₂ ++ p₃ = xs := by
    rw [List.append_assoc, hsplit₂, hsplit₁]
  refine ⟨p₁, p₂, p₃, hsplit, hp₁, hp₂, ?_⟩
  rcases hstop₂ with hnil | ⟨b, tail₂, htail₂, hover₂⟩
  · subst p₃
    simpa [load] using hcap₃
  · have hb₃ : b ∈ p₃ := by simp [htail₂]
    have hb₁ : b ∈ r₁ := by
      rw [← hsplit₂]
      exact List.mem_append.mpr (Or.inr hb₃)
    rcases hstop₁ with hnil | ⟨a, tail₁, htail₁, hover₁⟩
    · simp [hnil] at hb₁
    · have ha₁ : a ∈ r₁ := by simp [htail₁]
      have haC : w a ≤ C := (hw a (hr₁ a ha₁)).2
      have hbC : w b ≤ C := (hw b (hr₁ b hb₁)).2
      have hmass₁ : load w xs = load w p₁ + load w r₁ := by
        rw [← hsplit₁]
        simp [load, List.map_append, List.sum_append]
      have hmass₂ : load w r₁ = load w p₂ + load w p₃ := by
        rw [← hsplit₂]
        simp [load, List.map_append, List.sum_append]
      linarith

/-- Multiplicative three-bin packing.  In applications the entries are upper
endpoints of disjoint prime boxes.  The factor `M^2` supplies the two-overflow
slack needed for an arbitrary prescribed split into three levels. -/
theorem three_factor_partition (xs : List ℝ) (M Q₁ Q₂ Q₃ : ℝ)
    (hM : 1 ≤ M) (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂) (hQ₃ : 1 ≤ Q₃)
    (hx : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ M)
    (htotal : xs.prod * M ^ 2 ≤ Q₁ * Q₂ * Q₃) :
    ∃ p₁ p₂ p₃ : List ℝ, p₁ ++ p₂ ++ p₃ = xs ∧
      p₁.prod ≤ Q₁ ∧ p₂.prod ≤ Q₂ ∧ p₃.prod ≤ Q₃ := by
  have hxp : 0 < xs.prod := List.prod_pos (fun x hx' => by have := (hx x hx').1; linarith)
  have hMp : 0 < M := by linarith
  have hQ₁p : 0 < Q₁ := by linarith
  have hQ₂p : 0 < Q₂ := by linarith
  have hQ₃p : 0 < Q₃ := by linarith
  have hlog := Real.log_le_log (show 0 < xs.prod * M ^ 2 by positivity) htotal
  have hlogleft : Real.log (xs.prod * M ^ 2) = load Real.log xs + 2 * Real.log M := by
    rw [Real.log_mul (ne_of_gt hxp) (by positivity), Real.log_pow,
      Real.log_list_prod (fun x hx' => by have := (hx x hx').1; linarith)]
    rfl
  have hlogright : Real.log (Q₁ * Q₂ * Q₃) =
      Real.log Q₁ + Real.log Q₂ + Real.log Q₃ := by
    rw [Real.log_mul (by positivity) (ne_of_gt hQ₃p),
      Real.log_mul (ne_of_gt hQ₁p) (ne_of_gt hQ₂p)]
  rw [hlogleft, hlogright] at hlog
  have hw : ∀ x ∈ xs, 0 ≤ Real.log x ∧ Real.log x ≤ Real.log M := by
    intro x hx'
    constructor
    · exact Real.log_nonneg (hx x hx').1
    · exact Real.log_le_log (by have := (hx x hx').1; linarith) (hx x hx').2
  obtain ⟨p₁, p₂, p₃, hsplit, hp₁, hp₂, hp₃⟩ :=
    three_capacity_partition Real.log xs (Real.log M) (Real.log Q₁) (Real.log Q₂)
      (Real.log Q₃) (Real.log_nonneg hQ₁) (Real.log_nonneg hQ₂)
      (Real.log_nonneg hQ₃) hw hlog
  have prod_le (p : List ℝ) (Q : ℝ) (hQ : 0 < Q)
      (hsub : ∀ x ∈ p, x ∈ xs) (hload : load Real.log p ≤ Real.log Q) : p.prod ≤ Q := by
    have hpos : 0 < p.prod := List.prod_pos (fun x hx' => by
      have := (hx x (hsub x hx')).1
      linarith)
    apply (Real.log_le_log_iff hpos hQ).mp
    rw [Real.log_list_prod (fun x hx' => by
      have := (hx x (hsub x hx')).1
      linarith)]
    exact hload
  refine ⟨p₁, p₂, p₃, hsplit, ?_, ?_, ?_⟩
  · apply prod_le p₁ Q₁ hQ₁p _ hp₁
    intro x hx'
    rw [← hsplit]
    simp [hx']
  · apply prod_le p₂ Q₂ hQ₂p _ hp₂
    intro x hx'
    rw [← hsplit]
    simp [hx']
  · apply prod_le p₃ Q₃ hQ₃p _ hp₃
    intro x hx'
    rw [← hsplit]
    simp [hx']

#print axioms Erdos821TriplePacking.exists_prefix_cut
#print axioms Erdos821TriplePacking.three_capacity_partition
#print axioms Erdos821TriplePacking.three_factor_partition
end Erdos821TriplePacking
