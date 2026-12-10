import Submission.EG184.CyclePack184
import Submission.EG184.LongCycle184

/-! Quantitative greedy cycle packing; the standard upper bound with a logarithmic factor. -/

namespace EG184Work
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Pay one unit per `L` edges until the graph has at most `T` edges. -/
theorem strip_cycles (G : SimpleGraph V) (T L k : ℕ)
    (h : ∀ H ≤ G, T < H.edgeFinset.card →
      ∃ (a : V) (p : H.Walk a a), p.IsCycle ∧ L ≤ p.length)
    (hm : G.edgeFinset.card ≤ T + k * L) :
    ∃ H ≤ G, H.edgeFinset.card ≤ T ∧ cost G ≤ k + cost H := by
  induction k generalizing G with
  | zero => exact ⟨G, le_rfl, by simpa using hm, by simp⟩
  | succ k ih =>
    by_cases hsmall : G.edgeFinset.card ≤ T
    · exact ⟨G, le_rfl, hsmall, by omega⟩
    obtain ⟨a,p,hp,hl⟩ := h G le_rfl (Nat.lt_of_not_ge hsmall)
    obtain ⟨H', hle, he, hc⟩ := exists_cycle_residual p hp
    rw [Nat.succ_mul] at hm
    obtain ⟨H, hH, hT, hcost⟩ := ih H' (fun J hJ => h J (hJ.trans hle)) (by omega)
    exact ⟨H, hH.trans hle, hT, by omega⟩

/-- One absolute `n` budget for each factor two in average degree. -/
theorem cost_le_dyadic (G : SimpleGraph V) (i : ℕ)
    (hm : G.edgeFinset.card ≤ (2 ^ i) * Fintype.card V) :
    cost G ≤ (i + 1) * Fintype.card V := by
  induction i generalizing G with
  | zero => exact (cost_le_card_edgeFinset G).trans (by simpa only [Nat.zero_add, pow_zero] using hm)
  | succ i ih =>
    let n := Fintype.card V
    obtain ⟨H, -, he, hc⟩ := strip_cycles G (2 ^ i * n) (2 ^ i) n (fun J _ hJ => by
      obtain ⟨a,p,hp,hl⟩ := exists_cycle_of_mul_card_lt J (by positivity : 0 < 2 ^ i) hJ
      exact ⟨a,p,hp,by omega⟩) (by dsimp [n]; rw [pow_succ] at hm; nlinarith)
    have h := ih H he
    dsimp [n] at hc
    rw [Nat.succ_mul]
    omega

/-- Exact decompositions on all finite graphs into at most `(log₂ n + 2) n` pieces. -/
theorem exists_exact_log_bound (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, Exact G D ∧
      D.card ≤ ((Fintype.card V).log2 + 2) * Fintype.card V := by
  obtain ⟨D,hD,hC⟩ := exists_exact_cost G
  refine ⟨D,hD,hC.le.trans (cost_le_dyadic G _ ?_)⟩
  calc G.edgeFinset.card ≤ (Fintype.card V).choose 2 := card_edgeFinset_le_card_choose_two
    _ ≤ (Fintype.card V)^2 := Nat.choose_le_pow _ _
    _ ≤ 2^((Fintype.card V).log2 + 1) * Fintype.card V := by
      rw [pow_two]; exact Nat.mul_le_mul_right _ Nat.lt_log2_self.le


end EG184Work
