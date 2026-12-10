import Submission.NonFano.NFRowCounts

/-! Normalize the completed rows at one reference row, then rename them using
one column. No injectivity is imposed on the filled-in part of any column. -/
namespace NonFano.RowReduction
open Finset

/-- Translation rows on the column set. The summed errors are scaled by `k`,
the reciprocal of the input error fraction. -/
structure Based (N k : ℕ) where
  tr : Fin N → Perm N
  dom : Fin N → Fin N → Prop
  col : ∀ ⦃r s c⦄, dom r c → dom s c → tr r c = tr s c → r = s
  holes : k * (∑ r, ∑ c, miss (dom r c)) ≤ N^2
  squares : k * (∑ r, sqErr (tr r)) ≤ N^2
  clashes : k * (∑ r, ∑ s, ∑ c, clash (tr r) (tr s) c) ≤ 3*N^3

/-- After naming the rows by column labels, the induced binary operation
has few failures of commutativity. -/
structure Named (N k : ℕ) extends Based N k where
  swaps : k * (∑ a, ∑ b, miss (tr a b = tr b a)) ≤ 12*N^2

variable {N k : ℕ}

/-- Average the rectangle condition in its second row index. -/
lemma base_rows (hN : 0 < N) (T : Chart N)
    (hcell : k * failures (fun p : Fin N × Fin N => T.defined p.1 p.2) ≤ N^2)
    (hrect : k * failures (fun u : Fin N × Fin N × Fin N => T.rect u.1 u.2.1 u.2.2) ≤ N^3) :
    Nonempty (Based N k) := by
  classical
  let d (r s : Fin N) := sqErr ((T.perm s)⁻¹ * T.perm r)
  have hd : k * (∑ r, ∑ s, d r s) ≤ N^3 := by
    simpa only [failures_sum, Fintype.sum_prod_type, d, sqErr, hd_sum, Chart.rect,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using hrect
  have hslice : k * (∑ s, ∑ r, d r s) ≤ N^2 * N := by rw [sum_comm]; exact hd
  obtain ⟨s₀, hs₀⟩ := choose_slice hN (fun s => ∑ r, d r s) hslice
  let R (r : Fin N) := (T.perm s₀)⁻¹ * T.perm r
  change k * (∑ r, sqErr (R r)) ≤ N^2 at hs₀
  refine ⟨{ tr := R, dom := T.defined, col := ?_, holes := ?_, squares := hs₀, clashes := ?_ }⟩
  · intro r s c hr hs he
    exact T.col hr hs (((T.perm s₀)⁻¹).injective he)
  · simpa only [failures_sum, Fintype.sum_prod_type] using hcell
  · have hrel (r s : Fin N) : (R s)⁻¹ * R r = (T.perm s)⁻¹ * T.perm r := by simp [R, mul_assoc]
    have h (r s : Fin N) : (∑ c, clash (R r) (R s) c) ≤ sqErr (R r) + d r s + sqErr (R s) := by
      simpa only [hrel, d] using clash_le (R r) (R s)
    calc
      _ ≤ k * (∑ r, ∑ s, (sqErr (R r) + d r s + sqErr (R s))) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun r _ => sum_le_sum fun s _ => h r s)
      _ = (k * ∑ r, sqErr (R r)) * N + (k * ∑ r, ∑ s, d r s) + (k * ∑ r, sqErr (R r)) * N := by
        simp [sum_add_distrib, ← mul_sum]; ring
      _ ≤ N^2 * N + N^3 + N^2 * N :=
        add_le_add (add_le_add (Nat.mul_le_mul_right _ hs₀) hd) (Nat.mul_le_mul_right _ hs₀)
      _ = 3*N^3 := by ring

/-- Select a column by its *combined* hole and commutator cost. On its defined
part, evaluation there is a partial injection, which we extend to a permutation. -/
lemma name_rows (hN : 0 < N) (B : Based N k) : Nonempty (Named N k) := by
  classical
  let hole (r c : Fin N) := miss (B.dom r c)
  let cost (c : Fin N) := N * (∑ r, hole r c) + ∑ r, ∑ s, clash (B.tr r) (B.tr s) c
  have hcost : k * (∑ c, cost c) ≤ (4*N^2)*N := by
    have hh : (∑ c, ∑ r, hole r c) = ∑ r, ∑ c, hole r c := sum_comm
    have hc := sum_rotate (fun r s c => clash (B.tr r) (B.tr s) c)
    calc
      _ = N * (k * ∑ r, ∑ c, hole r c) + k * (∑ r, ∑ s, ∑ c, clash (B.tr r) (B.tr s) c) := by
        simp only [cost, sum_add_distrib, ← mul_sum, hh, hc]; ring
      _ ≤ N * N^2 + 3*N^3 := add_le_add (Nat.mul_le_mul_left N B.holes) B.clashes
      _ = _ := by ring
  obtain ⟨o, ho⟩ := choose_slice hN cost hcost
  let I := {r : Fin N // B.dom r o}
  have hi : Function.Injective (fun i : I => B.tr i.val o) :=
    fun i j he => Subtype.ext (B.col i.property j.property he)
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : I → Fin N) _
    Subtype.val_injective hi
  have name (r : Fin N) (hr : B.dom r o) : e r = B.tr r o := he ⟨r,hr⟩
  have pair (r s : Fin N) : miss (B.tr r (e s) = B.tr s (e r)) ≤
      hole r o + hole s o + clash (B.tr r) (B.tr s) o := by
    apply miss_three
    intro hr hs hc
    rwa [name r hr, name s hs]
  have hpairs : k * (∑ r, ∑ s, miss (B.tr r (e s) = B.tr s (e r))) ≤ 12*N^2 := by
    calc
      _ ≤ k * (∑ r, ∑ s, (hole r o + hole s o + clash (B.tr r) (B.tr s) o)) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun r _ => sum_le_sum fun s _ => pair r s)
      _ = k * (N * (∑ r, hole r o) + N * (∑ r, hole r o) + ∑ r, ∑ s, clash (B.tr r) (B.tr s) o) := by
        simp [sum_add_distrib, ← mul_sum]
      _ ≤ k * (cost o + cost o) := by
        apply Nat.mul_le_mul_left; dsimp only [cost]; omega
      _ ≤ 12*N^2 := by rw [Nat.mul_add]; omega
  let F (a : Fin N) := B.tr (e.symm a)
  refine ⟨{ tr := F, dom := fun a => B.dom (e.symm a), col := ?_, holes := ?_,
            squares := ?_, clashes := ?_, swaps := ?_ }⟩
  · intro a b c ha hb hab
    exact e.symm.injective (B.col ha hb hab)
  · rw [Equiv.sum_comp e.symm (fun r => ∑ c, miss (B.dom r c))]
    exact B.holes
  · dsimp only [F]; rw [Equiv.sum_comp e.symm (fun r => sqErr (B.tr r))]
    exact B.squares
  · dsimp only [F]; rw [sum_renamed e.symm (fun r s => ∑ c, clash (B.tr r) (B.tr s) c)]
    exact B.clashes
  · rw [← sum_renamed e (fun a b => miss (F a b = F b a))]
    simpa only [F, Equiv.symm_apply_apply] using hpairs

end NonFano.RowReduction
