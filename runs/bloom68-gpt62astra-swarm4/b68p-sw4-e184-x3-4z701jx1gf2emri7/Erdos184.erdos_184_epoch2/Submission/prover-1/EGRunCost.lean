import Submission.EGStages
import Submission.EGRun

/-! # Cost accounting for prefixes of extraction runs -/

namespace Erdos184.EG

variable {V : Type*} {E : Edges V} {S : Finset V} {t R : ℕ}

/-- Peel `X \ K` without separating the retained edges `K` from their context `F`. -/
private theorem cost_retain [DecidableEq (Sym2 V)] {F X K : Edges V}
    (hF : Disjoint F X) (hK : K ⊆ X) :
    cost (F ∪ X) ≤ cost (F ∪ K) + cost (X \ K) := by
  have hd : Disjoint (F ∪ K) (X \ K) := Finset.disjoint_union_left.mpr
    ⟨hF.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
  simpa only [Finset.union_assoc, Finset.union_sdiff_of_subset hK] using cost_union_le hd

namespace Run

variable (q : Run E S t R)

open scoped Classical in
/-- Charge the first `r` rounds, keeping the banks from round `j` with the residual
once that round is reached. The sum may also charge these banks. -/
theorem prefix_cost (j r : ℕ) (hr : r ≤ R) : cost E ≤
    cost ((if j < r then bankEdges (q.banks j) else ∅) ∪ q.residual r) +
      ∑ i ∈ Finset.range r, (cost (bankEdges (q.banks i)) + q.loss i) := by
  induction r with
  | zero => simp [q.initial]
  | succ r ih =>
    obtain ⟨d, hb, hw⟩ := q.nextRound r hr
    have hkeep := d.kept
    have hbw := d.weakDisj
    rw [hb, hw] at hkeep hbw
    let F : Edges V := if j < r then bankEdges (q.banks j) else ∅
    have hF : Disjoint F (q.residual r) := by
      dsimp only [F]
      split_ifs with h
      · exact q.peak_disjoint h (Nat.le_of_lt hr)
      · simp
    have hpeel : cost (F ∪ q.residual r) ≤
        cost (F ∪ (bankEdges (q.banks r) ∪ q.residual (r + 1))) + q.loss r :=
      cost_retain hF hkeep
    have hpart : cost (F ∪ (bankEdges (q.banks r) ∪ q.residual (r + 1))) ≤
        cost ((if j < r + 1 then bankEdges (q.banks j) else ∅) ∪ q.residual (r + 1)) +
          cost (bankEdges (q.banks r)) := by
      by_cases hj : j = r
      · subst j
        simp [F]
      · -- The peak context is unchanged; only the current banks are split off.
        have hsame : j < r + 1 ↔ j < r := by omega
        simp only [hsame]
        have hd : Disjoint (F ∪ q.residual (r + 1)) (bankEdges (q.banks r)) :=
          Finset.disjoint_union_left.mpr
            ⟨hF.mono_right (Finset.union_subset_iff.mp hkeep).1, hbw.symm⟩
        calc
          _ = cost ((F ∪ q.residual (r + 1)) ∪ bankEdges (q.banks r)) := by
            rw [Finset.union_assoc, Finset.union_comm (q.residual (r + 1))]
          _ ≤ _ := cost_union_le hd
    have hi := ih (Nat.le_of_lt hr)
    change cost E ≤ cost (F ∪ q.residual r) + _ at hi
    rw [Finset.sum_range_succ]
    omega

/-- At exponent `p`, the older losses use at most one vertex budget, and the
latest round uses at most one more. -/
theorem loss_prefix {r p : ℕ} (hr : r ≤ R) (hrpos : 0 < r)
    (ht : ∀ i < r, 10000 ≤ down^[i] t) (hp : p ≤ down^[r - 1] t) :
    (∑ i ∈ Finset.range r, q.loss i) * 2^p ≤ 2 * S.card := by
  induction r generalizing p with
  | zero => omega
  | succ r ih =>
    have hp' : p ≤ down^[r] t := by simpa using hp
    have hlast : q.loss r * 2^p ≤ S.card := by
      apply (Nat.mul_le_mul_left (q.loss r) ?_).trans (q.loss_bound hr)
      rw [param, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hprev : (∑ i ∈ Finset.range r, q.loss i) * 2^p ≤ S.card := by
      cases r with
      | zero => simp
      | succ k =>
        have hdrop : down^[k + 1] t < down^[k] t := by
          rw [Function.iterate_succ_apply']
          exact down_lt (ht k (by omega))
        -- The previous prefix can afford one more power of two.
        have hboost : p + 1 ≤ down^[k + 1 - 1] t := by simpa using hp'.trans_lt hdrop
        have h := ih (p := p + 1) (Nat.le_of_lt hr) (Nat.zero_lt_succ _)
          (fun i hi ↦ ht i (Nat.lt_succ_of_lt hi)) hboost
        rw [pow_succ, ← Nat.mul_assoc] at h
        omega
    rw [Finset.sum_range_succ, Nat.add_mul]
    omega

end Run
end Erdos184.EG
