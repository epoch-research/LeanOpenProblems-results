import Submission.TriDefs

/-!
# Extending a triangular pattern

Growth rescales each old entry by its cumulative product of steps. We absorb
these factors into the coefficients allowed by `Good`, reserving one extra
factor for the anchor's row index. The two updates only affect the new row.
-/

namespace Erdos172.Tri
open Function Finset

/-- Use the same product bound first for the steps, then for the row multipliers. -/
private lemma prod_bound {n R : ℕ} (hR : 0 < R) {f : ℕ → ℕ}
    (hf : ∀ i < n, 0 < f i ∧ f i ≤ R) (S : Finset ℕ) (hS : S ⊆ range n) :
    0 < ∏ j ∈ S, f j ∧ ∏ j ∈ S, f j ≤ R^n := by
  constructor
  · exact prod_pos fun j hj ↦ (hf j (mem_range.mp (hS hj))).1
  · refine (prod_le_pow_card S f R fun j hj ↦ (hf j (mem_range.mp (hS hj))).2).trans ?_
    exact Nat.pow_le_pow_right hR ((card_le_card hS).trans (card_range n).le)

private lemma run_bound {n R : ℕ} (hR : 0 < R) {t : ℕ → ℕ}
    (ht : ∀ i < n, 0 < t i ∧ t i ≤ R) :
    ∀ i < n, 0 < run t i ∧ run t i ≤ R^n :=
  fun i hi ↦ prod_bound hR ht (range (i+1)) (range_mono (Nat.succ_le_of_lt hi))

theorem grow_bound {n H R : ℕ} (hH : 0 < H) (hR : 0 < R)
    {k t : ℕ → ℕ} (hk : ∀ i < n, 0 < k i ∧ k i ≤ H) (ht : ∀ i < n, 0 < t i ∧ t i ≤ R) :
    ∀ i < n+1, 0 < (update (grow k t) n 1) i ∧ (update (grow k t) n 1) i ≤ H * R^n := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · rw [update_of_ne hi.ne, grow]
    obtain ⟨hk₀, hkH⟩ := hk i hi
    obtain ⟨hr₀, hrR⟩ := run_bound hR ht i hi
    exact ⟨Nat.mul_pos hk₀ hr₀, Nat.mul_le_mul hkH hrR⟩
  · rw [update_self]
    exact ⟨Nat.one_pos, Nat.mul_pos hH (Nat.pow_pos hR)⟩

/-- With the anchor value supplied separately, `Next` reads only the strict prefix. -/
private lemma next_prefix {K : Type} {n C : ℕ} {χ : ℤ → K} {x z : ℕ → ℤ} {y : ℤ}
    (hz : ∀ j < n, z j = x j) (h : Next n C χ x y) : Next n C χ z y := by
  have he (S : Finset ℕ) (hS : S ⊆ range n) (e : ℕ) : coeff z S e = coeff x S e :=
    congrArg ((e : ℤ) * ·) (prod_congr rfl fun j hj ↦ hz j (mem_range.mp (hS hj)))
  intro A hA c hc hcC T hT d hd
  have hsum : ∑ B ∈ T, coeff z B (d B) = ∑ B ∈ T, coeff x B (d B) :=
    sum_congr rfl fun B hB ↦ he B (hT B hB).1 (d B)
  rw [he A hA c, hsum]
  exact h A hA c hc hcC T hT d hd

/-- Absorb a pointwise scaling into the available coefficient budget. -/
private lemma good_rescale {K : Type} {n C L : ℕ} (hL : 0 < L)
    {χ : ℤ → K} {x z : ℕ → ℤ} {r : ℕ → ℕ}
    (hr : ∀ i < n, 0 < r i ∧ r i ≤ L) (hz : ∀ i, z i = (r i : ℤ) * x i)
    (h : Good n (C * L^(n+1)) χ x) : Good n C χ z := by
  have he (S : Finset ℕ) (e : ℕ) : coeff z S e = coeff x S (e * ∏ j ∈ S, r j) := by
    simp only [coeff, hz, prod_mul_distrib, Nat.cast_mul, Nat.cast_prod, mul_assoc]
  intro i hi A hA c hc hcC T hT d hd
  -- Each summand uses at most n factors, while the anchor also uses r i.
  let c' := c * ((∏ a ∈ A, r a) * r i)
  let d' (B : Finset ℕ) := d B * ∏ b ∈ B, r b
  obtain ⟨hA₀, hAL⟩ := prod_bound hL hr A (hA.trans (range_mono hi.le))
  obtain ⟨hi₀, hiL⟩ := hr i hi
  have hc' : 0 < c' := Nat.mul_pos hc (Nat.mul_pos hA₀ hi₀)
  have hc'le : c' ≤ C * L^(n+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul hcC (Nat.mul_le_mul hAL hiL)
  have hd' : ∀ B ∈ T, d' B ≤ C * L^(n+1) := by
    intro B hB
    have hb := (prod_bound hL hr B ((hT B hB).1.trans (range_mono hi.le))).2
    exact Nat.mul_le_mul (hd B hB) (hb.trans (Nat.pow_le_pow_right hL (Nat.le_succ n)))
  have anchor : coeff z A c * z i = coeff x A c' * x i := by
    rw [he, hz]
    simp only [coeff, c', Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm]
  rw [anchor]
  simp only [he]
  exact h i hi A hA c' hc' hc'le T hT d' hd'

theorem preserve {K : Type} {D n C R : ℕ} (hR : 0 < R) {χ : ℤ → K} {k t m : ℕ → ℕ} {q : ℕ}
    (ht : ∀ i < n, 0 < t i ∧ t i ≤ R)
    (h : Good n (C * (R^n)^(n+1)) χ (pattern D k m))
    (hn : Next n C χ (pattern D (grow k t) m)
      ((D:ℤ) * (((∏ i ∈ range n, m i) : ℕ) * (q:ℤ)))) :
    Good (n+1) C χ (pattern D (update (grow k t) n 1) (update m n q)) := by
  -- Even the inclusive product at an earlier index misses the update at n.
  have prefix_eq (j : ℕ) (hj : j < n) :
      pattern D (update (grow k t) n 1) (update m n q) j = pattern D (grow k t) m j := by
    have hnj : n ∉ range (j+1) := fun hmem ↦ hj.not_ge (Nat.le_of_lt_succ (mem_range.mp hmem))
    simp only [pattern, run, update_of_ne hj.ne, prod_update_of_notMem hnj]
  intro i hi
  refine next_prefix (x := pattern D (grow k t) m)
    (fun j hj ↦ prefix_eq j (hj.trans_le (Nat.le_of_lt_succ hi))) ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · rw [prefix_eq i hi]
    refine good_rescale (Nat.pow_pos hR) (run_bound hR ht) ?_ h i hi
    intro j
    simp only [pattern, grow, Nat.cast_mul, mul_assoc, mul_left_comm]
  · -- At the new index the scalar is 1 and the last step of the product is q.
    simpa only [pattern, run, update_self, Nat.cast_one, mul_one, prod_range_succ,
      prod_update_of_notMem notMem_range_self, Nat.cast_mul] using hn

end Erdos172.Tri
