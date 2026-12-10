import Submission.Proof.EdgeModelCount

/-! # Exact first-hit recursion for interval counts and parity spline counts

`P` is the pool allowed by the *parent*, not a completion to all smaller
primes. Split after an inclusive integer bound `r`; the sieve on the `p`
child uses just the labels in `P` strictly below `p`. Thus powers of the
first hit prime are not inadvertently discarded. For a full prime prefix
that child sieve is `Nat.primesBelow p`, even at an inclusive root.
-/

namespace Erdos970.Research.Brun.Edge.Model
open Finset
noncomputable section

/-- Telescope single-label partitions in increasing order of the labels. -/
private theorem first_hits (P : Finset ℕ) (r : ℕ) (F : Finset ℕ → ℝ) (G : ℕ → Finset ℕ → ℝ)
    (step : ∀ p ∈ P, ∀ Q ⊆ P, p ∉ Q → F (insert p Q) + G p Q = F Q) :
    F P + (∑ p ∈ P.filter (r < ·), G p (P.filter (· < p))) = F (P.filter (· ≤ r)) := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert p S hmax ih =>
    have hps : p ∉ S := fun h => (hmax p h).false
    rcases le_or_gt p r with hle | hgt
    · have hall : ∀ q ∈ insert p S, q ≤ r := by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact hle
        · exact (hmax q hq).le.trans hle
      simp only [filter_eq_self.mpr hall, filter_eq_empty_iff.mpr (fun q hq => not_lt.mpr (hall q hq)),
        sum_empty, add_zero]
    · have hS := ih (fun q hq Q hQ => step q (mem_insert_of_mem hq) Q (hQ.trans (subset_insert ..)))
      have hstep := step p (mem_insert_self ..) S (subset_insert ..) hps
      have hold : (∑ q ∈ S.filter (r < ·), G q ((insert p S).filter (· < q))) =
          ∑ q ∈ S.filter (r < ·), G q (S.filter (· < q)) := by
        refine sum_congr rfl fun q hq => ?_
        simp only [filter_insert, if_neg (not_lt.mpr (hmax q (mem_filter.mp hq).1).le)]
      rw [filter_insert (r < ·), if_pos hgt, sum_insert (fun h => hps (mem_filter.mp h).1),
        filter_insert (· < p), if_neg (lt_irrefl p), filter_eq_self.mpr hmax, hold,
        filter_insert (· ≤ r), if_neg hgt.not_ge]
      linarith only [hstep, hS]

/-- Buchstab identity for the model. `r` can be on either side of the top
of the pool; neither scale nor width is rounded on a child. -/
theorem sifted_buchstab {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) (r : ℕ) (σ h T : ℝ) :
    sifted σ h T P + (∑ p ∈ P.filter (r < ·), sifted (-σ) h (T/p) (P.filter (· < p))) =
      sifted σ h T (P.filter (· ≤ r)) :=
  first_hits P r _ _ fun p hp _ hQ hn => sifted_insert (fun q hq => hP q (hQ hq)) (hP p hp) hn σ h T

/-- The matching exact identity for the actual integer row: `a,m` are
inherited unchanged. Only the conductor changes from `d` to `d*p`. -/
theorem liv_buchstab {P : Finset ℕ} {d : ℕ} (hc : ∀ q ∈ P, d.Coprime q) (r : ℕ) (a : ℤ) (m : ℕ) :
    ((liv P d a m).card : ℝ) + (∑ p ∈ P.filter (r < ·), ((liv (P.filter (· < p)) (d*p) a m).card : ℝ)) =
      (liv (P.filter (· ≤ r)) d a m).card := by
  apply first_hits P r (fun Q => ((liv Q d a m).card : ℝ)) (fun p Q => ((liv Q (d*p) a m).card : ℝ))
  intro p hp Q _ _
  simpa only [livMass_one] using livMass_insert (hc p hp) (fun _ => 1) Q a m

/-- Unoriented difference, actual minus model (at *the same* scale). -/
def gap (σ h T : ℝ) (P : Finset ℕ) (d : ℕ) (a : ℤ) (m : ℕ) : ℝ :=
  ((liv P d a m).card : ℝ) - sifted σ h T P

/-- The parent gap plus the child gaps equals the small-prime seed gap.
Equivalently, one can propagate gaps with opposite orientation on children. -/
theorem gap_buchstab {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {d : ℕ} (hc : ∀ q ∈ P, d.Coprime q)
    (r : ℕ) (a : ℤ) (m : ℕ) (σ h T : ℝ) :
    gap σ h T P d a m + (∑ p ∈ P.filter (r < ·), gap (-σ) h (T/p) (P.filter (· < p)) (d*p) a m) =
      gap σ h T (P.filter (· ≤ r)) d a m := by
  simp only [gap, sum_sub_distrib]
  linarith only [liv_buchstab hc r a m, sifted_buchstab hP r σ h T]

/-- The real-length hypothesis for a recursive call; no integer quotient. -/
theorem child_length {m d : ℕ} {T : ℝ} (hlen : (m : ℝ) / d = T) (p : ℕ) :
    (m : ℝ) / (d*p : ℕ) = T/p := by rw [Nat.cast_mul, ← div_div, hlen]

/-- Coprimality inherited by the strict child. -/
theorem child_coprime {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {d : ℕ} (hc : ∀ q ∈ P, d.Coprime q)
    {p : ℕ} (hp : p ∈ P) : ∀ q ∈ P.filter (· < p), (d*p).Coprime q := by
  intro q hq
  obtain ⟨hq, hlt⟩ := mem_filter.mp hq
  exact (hc q hq).mul_left ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hlt.ne')

/-- At a root sieving through `z`, cutting strictly before any child `p`
gives exactly `primesBelow p`, independent of `z`. -/
theorem strict_primesLE {p z : ℕ} (hp : p ≤ z) : (Nat.primesLE z).filter (· < p) = Nat.primesBelow p := by
  ext q
  simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primesBelow]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le.trans hp, h.2⟩, h.1⟩⟩

end
end Erdos970.Research.Brun.Edge.Model
