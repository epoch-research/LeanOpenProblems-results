import Submission.LocalJ
import Submission.JointRowProb

/-! # Combining the local row probability bounds -/

namespace Erdos138.LocalPair

/-- A row combines a modular table and a bounded-integer table. Its two goodness
tests cost the sum of their error bounds, uniformly for each baseline mask. -/
theorem prob_good_row {ell k nH nJ H L M : ℕ} [Fact ell.Prime]
    (hk : k ≤ ell) (hn : 3 ≤ nJ) (hL : 2 ≤ L) (hM : 2 ≤ M) (t : ℝ)
    (ht : 0 ≤ t)
    (hlocH : (2 * (k+1:ℕ) * (ell:ℝ)^3) * Real.exp (-(nH : ℝ)/(8*L)) ≤ t)
    (hlocJ : 2 * ((H+1:ℕ):ℝ)^3 * Real.exp (-(nJ:ℝ)/(8*(M:ℝ))) ≤ t)
    (g : (ZMod ell → Fin L) → Fin (H+1) → Bool) :
    1 - 2*t ≤ QLocal.prob (fun w : (ZMod ell → Fin L) × (Fin (H+1) → Fin M) =>
      LocalQuad.GoodH ell nH k L w.1 ∧ LocalJ.GoodJ H nJ (g w.1) w.2) := by
  let : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
  let : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  rw [two_mul]
  change 1 - (t+t) ≤ JointRowProb.prob _
  exact JointRowProb.one_sub_add_le_prob_and (LocalQuad.GoodH ell nH k L)
    (fun x y => LocalJ.GoodJ H nJ (g x) y)
    ((LocalQuad.prob_not_GoodH (n0 := nH) hk hL).trans hlocH)
    (fun h _ => (LocalJ.prob_not_goodJ hn hM (g h)).trans hlocJ) ht

/-- The same certificate controls every longer row by restriction to its initial segment.
The conclusion unfolds `RowProtect.LongOK` definitionally, avoiding an import cycle. -/
theorem long_of_good {ell H k L M j0 : ℕ} (h : ZMod ell → Fin L) (w : Fin (H+1) → Fin M)
    (hgood : LocalJ.GoodJ H j0 (fun x => LocalQuad.hit h (x.val : ZMod ell)) w) :
    ∀ n : ℕ, j0 ≤ n → n ≤ k → ∀ q : Fin n → Fin (H+1), ∀ (C B : ℤ) (E : ℕ),
      E ≠ 0 → (∀ i, ((q i).val:ℤ)=C+B*i.val+(E:ℤ)*(i.val:ℤ)^2) →
      ∀ b : Bool, ∃ i, xor (LocalQuad.hit h ((q i).val:ZMod ell)) (LocalQuad.hit w (q i)) ≠ b := by
  intro n hn _ q C B E he hv b
  let inc (i : Fin j0) : Fin n := ⟨i.val, i.isLt.trans_le hn⟩
  obtain ⟨i,hi⟩ := hgood (fun i => q (inc i)) C B (E:ℤ) (by exact_mod_cast he)
    (fun i => hv (inc i)) b
  exact ⟨inc i,hi⟩

end Erdos138.LocalPair
