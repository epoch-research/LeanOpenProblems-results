import Submission.ESBase

/-! Adding an edge to a rooted process and reversing that edge. The unit weights on
adjacent pairs are symmetric, so the reversed process is again valid; adding the
edge costs at most one unit of terminal mass per host vertex, summed over all pins. -/

namespace ES

def budget {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℚ :=
  (G.degree v : ℚ) + 1

section

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The one-step process pinned at `v` gives one unit to each neighbor. -/
private def edgeProc (v : V) : Proc V
  | [] => budget G v
  | [w] => if G.Adj v w then 1 else 0
  | _ => 0

private theorem edgeSum (v : V) : (∑ w, edgeProc G v [w]) = (G.degree v : ℚ) :=
  (G.degree_eq_sum_if_adj (R := ℚ) v).symm

private theorem edgeCap (v : V) : Cap (budget G v) (fun w ↦ edgeProc G v [w]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    by_cases h : G.Adj v w <;> simp [edgeProc, h]
  · rw [edgeSum, budget]
    exact le_add_of_nonneg_right zero_le_one
  · intro w
    rw [edgeSum, budget]
    exact add_le_add le_rfl (by by_cases h : G.Adj v w <;> simp [edgeProc, h])

end

theorem branch {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hj : JoinLaw V) (k : ℕ) (b : V → Proc V) (hb : ∀ v, Valid k (b v))
    (hr : ∀ v, b v [] = budget G v) :
    ∃ c : V → Proc V, (∀ v, Valid (k+1) (c v)) ∧ (∀ v, c v [] = budget G v) ∧
      ((∑ v, total k (b v)) - (Fintype.card V : ℚ) ≤ ∑ v, total (k+1) (c v)) ∧
      ∀ v w (ys : List V), ys.length = k → 0 < c v (w::ys) →
        G.Adj v w ∧ v ∉ w::ys ∧ 0 < b w ys := by
  have ha (w : V) : Valid 1 (edgeProc G w) := ⟨edgeCap G w, (edgeCap G w).1⟩
  choose d hdValid hdPrefix hdMass hdFull using
    fun w ↦ hj 1 k (edgeProc G w) (b w) (ha w) (hb w) (hr w).symm
  simp only [Nat.add_comm 1 k] at hdValid hdMass
  -- Reverse just the first edge; its remaining tail still belongs to `d w`.
  let c (v : V) : Proc V
    | [] => budget G v
    | w :: ys => d w (v :: ys)
  have hfirst (v w : V) : c v [w] = edgeProc G v [w] := by
    change d w [v] = edgeProc G v [w]
    rw [hdPrefix w [v] (by simp)]
    exact if_congr (G.adj_comm w v) rfl rfl
  refine ⟨c, ?_, fun _ ↦ rfl, ?_, ?_⟩
  · intro v
    constructor
    · change Cap (budget G v) (fun w ↦ c v [w])
      simp_rw [hfirst]
      exact edgeCap G v
    · intro w
      exact (hdValid w).2 v
  · calc
      (∑ v, total k (b v)) - (Fintype.card V : ℚ)
          = ∑ v, (total k (b v) - 1) := by simp [Finset.sum_sub_distrib]
      _ ≤ ∑ w, total (k+1) (d w) := by
        apply Finset.sum_le_sum
        intro w _
        have h := hdMass w
        change (∑ x, edgeProc G w [x]) + total k (b w) - budget G w ≤ _ at h
        rw [edgeSum, budget] at h
        linarith only [h]
      _ = ∑ v, total (k+1) (c v) := by
        change (∑ w, ∑ v, total k (tail (d w) v)) = ∑ v, ∑ w, total k (tail (d w) v)
        exact Finset.sum_comm
  · intro v w ys hlen hpos
    obtain ⟨he, hbpos, hdis⟩ := hdFull w [v] ys rfl hlen hpos
    have hwv : G.Adj w v := by
      by_contra hn
      simp [edgeProc, hn] at he
    refine ⟨hwv.symm, ?_, hbpos⟩
    exact fun hm ↦ (List.mem_cons.mp hm).elim hwv.ne' (List.singleton_disjoint.mp hdis)

end ES
