import Submission.Choose
import Submission.Primes
import Submission.Paths
import Submission.Profiles
import Submission.Asymptotics

/-! # Progression-avoiding two-colorings at arbitrary exponential rates

Write each integer using `n³` digits. The first coloring table uses a label
formed from the quotients at the digit scales. On a progression of length `k`,
each scale contributes a floor word in two parameters, so there are few distinct
label words (`card_label_words`). Also, comparison of any two pairs of equal
labels shows that all such pairs have parallel digit displacements (`geometry`).
The squared digit norm therefore has a quadratic law on each label fiber, with
one positive leading coefficient after clearing a common denominator.

Now take `k = n¹⁰`. The two frequency cutoffs are `n⁶` and `n⁸`. The common curvature leaves at most `n² / 1000` exceptional
labels, so their sites at frequencies up to the upper cutoff cost at most a
thousandth of the progression. At larger frequencies the exact quadratic word
is used and needs no exceptional-label exclusion.
-/

namespace E138

open Filter

theorem superexp_boxes (A : ℕ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, BoxColor (n^10) (2^(A*n^10)) := by
  obtain ⟨D, hbank⟩ := prime_bank A hA
  filter_upwards [hbank, eventual_budget A D hA, eventually_ge_atTop 2] with n hP hbu hn
  obtain ⟨P, hP, hbad⟩ := hP
  have hn' : 0 < n := by omega
  have hk : 2 ≤ n^10 := hn.trans (Nat.le_self_pow (by decide) n)
  have hT : 2 ≤ 2^(A*n^7) := Nat.le_self_pow (by positivity) 2
  have hq : (1:ℝ) ≤ 10000*((A:ℝ)+1) := by linarith [show (0 : ℝ) ≤ A by positivity]
  have hlen : (2^(A*n^7))^(n^3) = 2^(A*n^10) := by rw [← pow_mul]; congr 1; ring
  rw [← hlen]
  apply paths_to_box (b := 4*(n^10)^2+2) (l := n^6) (u := n^8) (S := n^4) (R := n^2)
    hk (by positivity) hT le_rfl (by rw [← pow_add]) (by rw [← pow_add]) P hP
  intro σ inst Y E law hy hY hM hB hA'
  obtain ⟨f,g,j,hcert⟩ := choose_tables Y E law P (fun v => ⟨(hP v).1,(hP v).2.1⟩)
    (by positivity) hq hY hM hB hA' hbu
  refine ⟨f,g,j, fun s => certificate_colors (by positivity)
    (Nat.pow_le_pow_right hn' (by decide)) hq (hy s) ?_ (hcert s)⟩
  rw [← Nat.mul_assoc]
  calc
    _ ≤ n^2 * n^8 := Nat.mul_le_mul_right _ (hbad _ (law s).cpos (law s).cle)
    _ = _ := by ring

end E138
