import FormalConjecturesUtil

/-!
# A three-label covering lemma for a square

Label the bottom edge with 0 and 1, exclude 1 on the left and 0 on the right,
and label the top edge with 2. The oriented number of `0 → 1` transitions is 1
on the bottom and 0 on the top. If every cell of a grid misses some label, this
number is conserved from row to row. Taking a grid subordinate to the open
complements gives the corresponding intersection theorem for closed sets.
-/

namespace Erdos508.Geometry.TripleSquare
open Set
open scoped unitInterval

/-- Boundary conditions on a side label (corners satisfy both incident conditions). -/
def SideRule (p : I × I) (a : Fin 3) : Prop :=
  (p.1 = 0 → a ≠ 1) ∧ (p.1 = 1 → a ≠ 0) ∧ (p.2 = 0 → a ≠ 2) ∧ (p.2 = 1 → a = 2)

/-- The signed number of `0 → 1` transitions on a single oriented edge. -/
private def edge (a b : Fin 3) : ℤ :=
  if a = 2 ∨ b = 2 then 0 else (b.val : ℤ) - a.val

/-- Traversing a cell along either of two routes gives the same count if one
label is missing from its four corners. -/
private theorem cell_count : ∀ a b d e k : Fin 3, a ≠ k → b ≠ k → d ≠ k → e ≠ k →
    edge a b - edge d e = edge a d - edge b e := by decide

private theorem grid_obstruction (n : ℕ) (c : ℕ → ℕ → Fin 3)
    (left : ∀ j ≤ n, c 0 j ≠ 1) (right : ∀ j ≤ n, c n j ≠ 0)
    (bottom : ∀ i ≤ n, c i 0 ≠ 2) (top : ∀ i ≤ n, c i n = 2)
    (missing : ∀ i < n, ∀ j < n, ∃ k, c i j ≠ k ∧ c (i+1) j ≠ k ∧
      c i (j+1) ≠ k ∧ c (i+1) (j+1) ≠ k) : False := by
  let H (j i : ℕ) := edge (c i j) (c (i+1) j)
  let V (j i : ℕ) := edge (c i j) (c i (j+1))
  let S (j : ℕ) := ∑ i ∈ Finset.range n, H j i
  have row (j : ℕ) (hj : j < n) : S j - S (j+1) = 0 := calc
    _ = ∑ i ∈ Finset.range n, (H j i - H (j+1) i) := (Finset.sum_sub_distrib _ _).symm
    _ = ∑ i ∈ Finset.range n, (V j i - V j (i+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨k, ha, hb, hd, he⟩ := missing i (Finset.mem_range.mp hi) j hj
        exact cell_count _ _ _ _ k ha hb hd he
    _ = V j 0 - V j n := Finset.sum_range_sub' _ _
    _ = 0 := by
        have side : ∀ a b : Fin 3, (a ≠ 1 ∧ b ≠ 1) ∨ (a ≠ 0 ∧ b ≠ 0) → edge a b = 0 := by decide
        rw [show V j 0 = 0 from side _ _ (.inl ⟨left j hj.le, left _ hj⟩),
          show V j n = 0 from side _ _ (.inr ⟨right j hj.le, right _ hj⟩), sub_self]
  have hrows : S 0 - S n = 0 := by
    rw [← Finset.sum_range_sub' S n]
    exact Finset.sum_eq_zero fun j hj => row j (Finset.mem_range.mp hj)
  have htop : S n = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [H, edge, top i (Finset.mem_range.mp hi).le]
  have hbot : S 0 = 1 := calc
    _ = ∑ i ∈ Finset.range n, ((c (i+1) 0).val - (c i 0).val : ℤ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        simp [H, edge, bottom i hi'.le, bottom (i+1) hi']
    _ = ((c n 0).val - (c 0 0).val : ℤ) := Finset.sum_range_sub (fun i => ((c i 0).val : ℤ)) n
    _ = 1 := by
        have atLeft : ∀ a : Fin 3, a ≠ 1 → a ≠ 2 → a = 0 := by decide
        have atRight : ∀ a : Fin 3, a ≠ 0 → a ≠ 2 → a = 1 := by decide
        rw [atLeft _ (left 0 (Nat.zero_le n)) (bottom 0 (Nat.zero_le n)),
          atRight _ (right 0 (Nat.zero_le n)) (bottom n le_rfl)]
        decide
  omega

/-- A closed three-label cover of a square satisfying `SideRule` has a point
in all three sets. No regularity of the closed pieces is needed. -/
theorem exists_all_labels (A : Fin 3 → Set (I × I)) (hA : ∀ k, IsClosed (A k))
    (cover : ∀ p, ∃ k, p ∈ A k) (boundary : ∀ p k, p ∈ A k → SideRule p k) :
    ∃ p, ∀ k, p ∈ A k := by
  classical
  by_contra! none
  have hcover : univ ⊆ ⋃ k, (A k)ᶜ := fun p _ => mem_iUnion.mpr (none p)
  obtain ⟨t, ht0, ht, ⟨n, hn⟩, hcell⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self (fun k => (hA k).isOpen_compl) hcover
  choose f hf using cover
  let c (i j : ℕ) := f (t i, t j)
  have sides (i j : ℕ) : SideRule (t i, t j) (c i j) := boundary _ _ (hf _)
  apply grid_obstruction n c
  · exact fun j _ => (sides 0 j).1 ht0
  · exact fun j _ => (sides n j).2.1 (hn n le_rfl)
  · exact fun i _ => (sides i 0).2.2.1 ht0
  · exact fun i _ => (sides i n).2.2.2 (hn n le_rfl)
  · intro i _ j _
    obtain ⟨k, hk⟩ := hcell i j
    have avoid (p : I × I) (hp : p ∈ Icc (t i) (t (i+1)) ×ˢ Icc (t j) (t (j+1))) : f p ≠ k :=
      fun he => hk hp (he ▸ hf p)
    have hstep (m : ℕ) : t m ≤ t (m+1) := ht (Nat.le_succ _)
    exact ⟨k, avoid _ ⟨left_mem_Icc.mpr (hstep i), left_mem_Icc.mpr (hstep j)⟩,
      avoid _ ⟨right_mem_Icc.mpr (hstep i), left_mem_Icc.mpr (hstep j)⟩,
      avoid _ ⟨left_mem_Icc.mpr (hstep i), right_mem_Icc.mpr (hstep j)⟩,
      avoid _ ⟨right_mem_Icc.mpr (hstep i), right_mem_Icc.mpr (hstep j)⟩⟩

end Erdos508.Geometry.TripleSquare
