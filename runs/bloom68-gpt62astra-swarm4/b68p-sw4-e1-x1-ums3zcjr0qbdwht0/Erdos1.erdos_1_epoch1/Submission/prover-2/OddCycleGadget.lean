import FormalConjecturesUtil

/-! The exact one-real-port property of the odd-cycle gadget at c=1/2.
For p=2*k+3, take block coordinates x,z(0),...,z(2*k+1). The interior
inequalities |(I+P/2)w|<1 are precisely the hypotheses of `one_port_real`.
This file formalizes the local gadget, not the full lattice or integer transfer.
-/
namespace OddCycleGadget

private def Chain (z : ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ i < k, -1 ≤ 2 * z i + z (i+1) ∧ 2 * z i + z (i+1) ≤ 1

private lemma Chain.mono {z : ℕ → ℤ} {k l : ℕ} (h : Chain z k) (hl : l ≤ k) : Chain z l :=
  fun i hi => h i (lt_of_lt_of_le hi hl)

private lemma pos_even (z : ℕ → ℤ) (k : ℕ) (h : Chain z (2*k)) (hz : 1 ≤ z 0) :
    1 ≤ z (2*k) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have hp := ih (h.mono (by omega))
    have h1 := h (2*k) (by omega)
    have h2 := h (2*k+1) (by omega)
    have e : 2 * (k+1) = (2*k+1)+1 := by omega
    rw [e]
    omega

private lemma neg_even (z : ℕ → ℤ) (k : ℕ) (h : Chain z (2*k)) (hz : z 0 ≤ -1) :
    z (2*k) ≤ -1 := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have hp := ih (h.mono (by omega))
    have h1 := h (2*k) (by omega)
    have h2 := h (2*k+1) (by omega)
    have e : 2 * (k+1) = (2*k+1)+1 := by omega
    rw [e]
    omega

private lemma tail_sum (z : ℕ → ℤ) (k : ℕ) (h : Chain z k) (hb : -1 ≤ z k ∧ z k ≤ 1) :
    (∑ i ∈ Finset.range (k+1), z i) = 0 ∨ (∑ i ∈ Finset.range (k+1), z i) = z k := by
  induction k with
  | zero => right; simp
  | succ k ih =>
    have h1 := h k (by omega)
    have h0 : -1 ≤ z k ∧ z k ≤ 1 := by constructor <;> omega
    have h2 := ih (h.mono (by omega)) h0
    simp only [Finset.sum_range_succ] at *
    rcases h2 with he | he <;> omega

private theorem one_port (z : ℕ → ℤ) (x : ℝ) (k : ℕ)
    (h0 : |2*x + (z 0 : ℝ)| < 2) (h : Chain z (2*k+1))
    (hl : |2*(z (2*k+1) : ℝ) + x| < 2) :
    |x + ((∑ i ∈ Finset.range (2*k+2), z i : ℤ) : ℝ)| < 1 := by
  rw [abs_lt] at h0 hl ⊢
  have hlast := h (2*k) (by omega)
  have hc : Chain z (2*k) := h.mono (by omega)
  have hx : -1 < x ∧ x < 1 := by
    constructor
    · by_contra! hn
      have ha : 0 < (z 0 : ℝ) := by linarith [h0.1]
      have hi : (0:ℤ) < z 0 := by exact_mod_cast ha
      have hp := pos_even z k hc (by omega)
      have hq : z (2*k+1) ≤ -1 := by omega
      have hq' : (z (2*k+1) : ℝ) ≤ -1 := by exact_mod_cast hq
      linarith [hl.1]
    · by_contra! hn
      have ha : (z 0 : ℝ) < 0 := by linarith [h0.2]
      have hi : z 0 < (0:ℤ) := by exact_mod_cast ha
      have hp := neg_even z k hc (by omega)
      have hq : 1 ≤ z (2*k+1) := by omega
      have hq' : 1 ≤ (z (2*k+1) : ℝ) := by exact_mod_cast hq
      linarith [hl.2]
  have hlow : (-2:ℝ) < (z (2*k+1) : ℝ) := by linarith [hl.1, hx.2]
  have hupp : (z (2*k+1) : ℝ) < (2:ℝ) := by linarith [hl.2, hx.1]
  have hLI : (-2:ℤ) < z (2*k+1) := by exact_mod_cast hlow
  have hUI : z (2*k+1) < (2:ℤ) := by exact_mod_cast hupp
  have hs := tail_sum z (2*k+1) h (by constructor <;> omega)
  rcases hs with he | he
  · rw [he]; simpa using hx
  · rw [he]
    have hcases : z (2*k+1) = -1 ∨ z (2*k+1) = 0 ∨ z (2*k+1) = 1 := by omega
    rcases hcases with hh | hh | hh <;> rw [hh] at hl ⊢ <;>
      norm_num at hl ⊢ <;> constructor <;> linarith [hx.1,hx.2,hl.1,hl.2]

/-- For a real first coordinate and integer tail of an odd block, if every
cyclic neighboring expression `2*w_i+w_(i+1)` has absolute value less than
2, the unweighted total sum has absolute value strictly less than one. -/
theorem one_port_real (z : ℕ → ℤ) (x : ℝ) (k : ℕ)
    (h0 : |2*x + (z 0 : ℝ)| < 2)
    (h : ∀ i < 2*k+1, |2*(z i : ℝ) + (z (i+1) : ℝ)| < 2)
    (hl : |2*(z (2*k+1) : ℝ) + x| < 2) :
    |x + ((∑ i ∈ Finset.range (2*k+2), z i : ℤ) : ℝ)| < 1 := by
  apply one_port z x k h0 _ hl
  intro i hi
  obtain ⟨ha,hb⟩ := abs_lt.mp (h i hi)
  have ha' : (-2:ℤ) < 2*z i+z (i+1) := by exact_mod_cast ha
  have hb' : 2*z i+z (i+1) < (2:ℤ) := by exact_mod_cast hb
  constructor <;> omega

private lemma tail_zero (z : ℕ → ℤ) (k : ℕ) (h : Chain z k) (hz : z k = 0) :
    ∀ i ≤ k, z i = 0 := by
  induction k with
  | zero =>
    intro i hi
    have h0 : i=0 := by omega
    simpa [h0] using hz
  | succ k ih =>
    have h1 := h k (by omega)
    have h0 : z k = 0 := by omega
    intro i hi
    by_cases hii : i ≤ k
    · exact ih (h.mono (by omega)) h0 i hii
    · have : i=k+1 := by omega
      simpa [this] using hz

/-- If the exceptional coordinate is integral too, a short block is zero. -/
theorem integer_block (z : ℕ → ℤ) (x : ℤ) (k : ℕ)
    (h0 : |2*x + z 0| < 2)
    (h : ∀ i < 2*k+1, |2*z i + z (i+1)| < 2)
    (hl : |2*z (2*k+1) + x| < 2) :
    x = 0 ∧ ∀ i ≤ 2*k+1, z i = 0 := by
  have H : Chain z (2*k+1) := by
    intro i hi
    obtain ⟨ha,hb⟩ := abs_lt.mp (h i hi)
    constructor <;> omega
  have hc : Chain z (2*k) := H.mono (by omega)
  have he := H (2*k) (by omega)
  rw [abs_lt] at h0 hl
  have hx : x=0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · have hp := pos_even z k hc (by omega)
      omega
    · have hp := neg_even z k hc (by omega)
      omega
  exact ⟨hx, tail_zero z _ H (by omega)⟩

end OddCycleGadget
