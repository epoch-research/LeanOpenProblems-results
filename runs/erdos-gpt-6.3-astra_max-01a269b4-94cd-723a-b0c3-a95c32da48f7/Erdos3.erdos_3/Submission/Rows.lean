import Submission.Local

/-!
# A bound on compatible collections of translated rows

In the array with `(j,t)` entry `a + (j-1)c + td`, write down in each row
the set of columns that hit `S`. A collection of row types is compatible
if from any ordered list of `k` of them one can select columns whose indices
are in arithmetic progression, in either direction, allowing repetition.
We may count *all* rows of these types at once in the local density bound.
-/

namespace Erdos3

/-- Zero-based column indices in the row with first entry `x`. -/
def row (S : Finset ℕ) (x d q : ℕ) : Finset ℕ :=
  (Finset.range q).filter fun t ↦ x + t*d ∈ S

def Compatible (k : ℕ) (C : Finset (Finset ℕ)) : Prop :=
  ∀ U : ℕ → Finset ℕ, (∀ i < k, U i ∈ C) → ∃ u v : ℕ,
    (∀ i < k, u + i*v ∈ U i) ∨ (∀ i < k, u + (k-1-i)*v ∈ U i)

/-- Rows are numbered from `1` to `m`. -/
def selected (C : Finset (Finset ℕ)) (S : Finset ℕ) (a c d m q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).filter fun j ↦ row S (a+(j-1)*c) d q ∈ C

/-- A positive step in row indices cannot cancel a reversed column step. -/
def NoCollapse (m c d : ℕ) : Prop :=
  ∀ l : ℕ, 0 < l → l < m → ∀ v : ℕ, l*c ≠ v*d

theorem noCollapse_of_le {m c d : ℕ} (hc : 0 < c) (hd : m*c ≤ d) : NoCollapse m c d := by
  intro l hl hl' v
  cases v with
  | zero => simpa using (Nat.mul_pos hl hc).ne'
  | succ v =>
    have h := (Nat.mul_lt_mul_of_pos_right hl' hc).trans_le hd
    rw [Nat.succ_mul]
    omega

private theorem run_skew {k x s p : ℕ} {S : Finset ℕ} (hne : s ≠ p)
    (h : ∀ i < k, x + i*s + (k-1-i)*p ∈ S) : Run S k := by
  have he (i a : ℕ) (hi : i < k) : (k-1-i)*a + i*a = (k-1)*a := by
    rw [← add_mul, show k - 1 - i + i = k-1 by omega]
  rcases lt_or_gt_of_ne hne with hp | hs
  · refine ⟨x + (k-1)*s, p-s, by omega, ?_⟩
    intro i hi
    have h' := h (k-1-i) (by omega)
    rw [show k-1-(k-1-i) = i by omega] at h'
    have h1 := he i s hi
    have h2 := Nat.mul_le_mul_left i hp.le
    rw [Nat.mul_sub, show x + (k-1)*s + (i*p - i*s) = x + (k-1-i)*s + i*p by omega]
    exact h'
  · refine ⟨x + (k-1)*p, s-p, by omega, ?_⟩
    intro i hi
    have h1 := he i p hi
    have h2 := Nat.mul_le_mul_left i hs.le
    rw [Nat.mul_sub, show x + (k-1)*p + (i*s - i*p) = x + i*s + (k-1-i)*p by omega]
    exact h i hi

theorem selected_free {k a c d m q : ℕ} {C : Finset (Finset ℕ)} {S : Finset ℕ}
    (hk : 1 < k) (hf : ¬ Run S k) (hC : Compatible k C) (hc : 0 < c)
    (hn : NoCollapse m c d) : (selected C S a c d m q : Set ℕ).IsAPOfLengthFree k := by
  rw [free_iff hk]
  rintro ⟨b, l, hl, h⟩
  have hb : 1 ≤ b := by
    have h0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (h 0 (by omega))).1).1
    simpa using h0
  have hlm : l < m := by
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (h 1 hk)).1).2
    rw [one_mul] at h1
    omega
  let U := fun i : ℕ ↦ row S (a + (b+i*l-1)*c) d q
  obtain ⟨u,v,hcol⟩ := hC U (fun i hi ↦ (Finset.mem_filter.mp (h i hi)).2)
  let x := a + (b-1)*c + u*d
  have hmem (i j : ℕ) (hij : u+j*v ∈ U i) : x + i*(l*c) + j*(v*d) ∈ S := by
    have h' := (Finset.mem_filter.mp hij).2
    rw [show b+i*l-1 = b-1+i*l by omega] at h'
    convert h' using 1
    unfold x
    ring
  apply hf
  rcases hcol with hcol | hcol
  · refine ⟨x, l*c + v*d, by have := Nat.mul_pos hl hc; omega, ?_⟩
    intro i hi
    rw [mul_add, ← add_assoc]
    exact hmem i i (hcol i hi)
  · exact run_skew (hn l hl hlm v) (fun i hi ↦ hmem i _ (hcol i hi))

/-- Local spread persists when a single marked column is replaced by
any compatible collection of row types. -/
theorem BestBelow.selected_bound {k r N a c d m q : ℕ} {C : Finset (Finset ℕ)}
    {S : Finset ℕ} (h : BestBelow k r N S.card) (hk : 1 < k) (hf : ¬ Run S k)
    (hC : Compatible k C) (hc : 0 < c) (hn : NoCollapse m c d)
    (hm : 0 < m) (hm' : m ≤ N) :
    logWeight r m * (N * (selected C S a c d m q).card)^r ≤
      logWeight r N * (m * S.card)^r :=
  h.bound hm hm' (Finset.filter_subset _ _) (selected_free hk hf hC hc hn)

end Erdos3
