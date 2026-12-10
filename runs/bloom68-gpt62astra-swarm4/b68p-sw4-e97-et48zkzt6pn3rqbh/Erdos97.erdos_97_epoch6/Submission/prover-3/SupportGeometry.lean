import Submission.Core

/-! A common vertical coefficient lets us propagate adjacent support comparisons
when both the horizontal coordinate and the horizontal coefficient increase. -/

namespace E97.Packet

private lemma chain_edges {n : ℕ} (r : Fin (n+1) → Fin (n+1) → Prop)
    (trans : ∀ {i j k}, i < j → j < k → r i j → r j k → r i k)
    (edge : ∀ j : Fin n, r j.castSucc j.succ) {i j} (hi : i < j) : r i j := by
  induction j using Fin.induction with
  | zero => exact (Fin.not_lt_zero i hi).elim
  | succ j ih =>
    obtain he|hl := (Fin.le_castSucc_iff.mpr hi).eq_or_lt
    · exact he ▸ edge j
    · exact trans hl j.castSucc_lt_succ (ih hl) (edge j)

def score (a b x y : ℤ) := a*x + b*y

/-- Monotone horizontal slopes and the two supporting inequalities on each
adjacent pair imply all directed supporting inequalities in the packet. -/
theorem chain {n : ℕ} (x y a : Fin (n+1) → ℤ) (b m : ℤ) (hm : 0 ≤ m)
    (h : ∀ j : Fin n, x j.castSucc ≤ x j.succ ∧ a j.castSucc ≤ a j.succ ∧
      score (a j.castSucc) b (x j.succ) (y j.succ) + m < score (a j.castSucc) b (x j.castSucc) (y j.castSucc) ∧
      score (a j.succ) b (x j.castSucc) (y j.castSucc) + m < score (a j.succ) b (x j.succ) (y j.succ))
    {k t : Fin (n+1)} (hne : t ≠ k) : score (a k) b (x t) (y t) + m < score (a k) b (x k) (y k) := by
  let p (i : Fin (n+1)) := score (a k) b (x i) (y i)
  have mono : Monotone a := Fin.monotone_iff_le_succ.mpr fun i => (h i).2.1
  let r (i j : Fin (n+1)) := (j ≤ k → p i + m < p j) ∧ (k ≤ i → p j + m < p i)
  have trans {i j l} (hij : i < j) (hjl : j < l) (h1 : r i j) (h2 : r j l) : r i l := by
    constructor
    · intro hl
      linarith [h1.1 (hjl.le.trans hl), h2.1 hl]
    · intro hi
      linarith [h1.2 hi, h2.2 (hi.trans hij.le)]
  have edge (j : Fin n) : r j.castSucc j.succ := by
    obtain ⟨hx, _, hL, hR⟩ := h j
    simp only [r, p, score] at *
    constructor
    · intro hj
      have hh := mul_nonneg (sub_nonneg.mpr (mono hj)) (sub_nonneg.mpr hx)
      linarith only [hh, hR]
    · intro hj
      have hh := mul_nonneg (sub_nonneg.mpr (mono hj)) (sub_nonneg.mpr hx)
      linarith only [hh, hL]
  obtain ht|ht := lt_or_gt_of_ne hne
  · exact (chain_edges r trans edge ht).1 le_rfl
  · exact (chain_edges r trans edge ht).2 le_rfl

end E97.Packet
