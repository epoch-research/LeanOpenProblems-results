import Submission.Parameters

/-!
# A slowly diverging edge-deletion budget

The budget is the dyadic value at the first certificate threshold covering the
input size.  Its divergence uses only a finite bound on the earlier thresholds,
not monotonicity of the threshold sequence.
-/

namespace Erdos74Proof

open scoped BigOperators

/-- The profile threshold dominates its stage index. -/
theorem le_profileThreshold (j : ℕ) : j ≤ profileThreshold j := by
  unfold profileThreshold
  calc
    j ≤ 4 * colorRadius (j + 1) + 4 := by
      unfold colorRadius
      omega
    _ ≤ (4 * colorRadius (j + 1) + 4) * (2 ^ (j + 3) + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ (by positivity)

/-- The certificate threshold dominates its stage index. -/
theorem le_certificateThreshold (j : ℕ) : j ≤ certificateThreshold j :=
  (le_profileThreshold j).trans (le_certBound _ _)

/-- Every input size is covered by some certificate threshold. -/
theorem exists_certificateThreshold (n : ℕ) : ∃ j, n ≤ certificateThreshold j :=
  ⟨n, le_certificateThreshold n⟩

/-- The dyadic budget at the least certificate stage covering `n`. -/
noncomputable def slowBudget (n : ℕ) : ℕ :=
  2 ^ Nat.find (exists_certificateThreshold n)

/-- Below the certificate threshold at stage `j`, the budget is at most `2 ^ j`. -/
theorem slowBudget_le {n j : ℕ} (h : n ≤ certificateThreshold j) :
    slowBudget n ≤ 2 ^ j := by
  unfold slowBudget
  exact Nat.pow_le_pow_right (by decide)
    (Nat.find_min' (exists_certificateThreshold n) h)

/-- The slow budget tends to infinity, without any monotonicity hypothesis on
`certificateThreshold`. -/
theorem slowBudget_tendsto : Filter.Tendsto slowBudget Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro b
  refine ⟨(∑ j ∈ Finset.range (b + 1), certificateThreshold j) + 1, ?_⟩
  intro n hn
  have hindex : b < Nat.find (exists_certificateThreshold n) := by
    by_contra hindex
    have hmem : Nat.find (exists_certificateThreshold n) ∈ Finset.range (b + 1) :=
      Finset.mem_range.mpr (by omega)
    have hsum : certificateThreshold (Nat.find (exists_certificateThreshold n)) ≤
        ∑ j ∈ Finset.range (b + 1), certificateThreshold j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) hmem
    have hspec := Nat.find_spec (exists_certificateThreshold n)
    omega
  exact hindex.le.trans (Nat.le_of_lt Nat.lt_two_pow_self)

universe u
variable {V : Type u}

/-- A deletion budget on each finite vertex set supplies a simultaneous local
bipartite edge cover at every dyadic stage. -/
theorem local_edgecovers_of_budget (G : SimpleGraph V)
    (h : ∀ s : Finset V, ∃ E : Finset (Sym2 V),
      E.card ≤ slowBudget s.card ∧
        ColorOn (G.deleteEdges (E : Set (Sym2 V))) (s : Set V) 2) :
    ∀ j, ∃ E : Finset (Sym2 V), E.card ≤ 2 ^ j ∧
      LocalBip (G.deleteEdges (E : Set (Sym2 V))) (profileThreshold j) := by
  intro j
  apply exists_localBip_edgecover G (profileThreshold j) (2 ^ j)
  intro s hs
  obtain ⟨E, hE, hcolor⟩ := h s
  exact ⟨E, hE.trans (slowBudget_le (j := j) hs), hcolor⟩

end Erdos74Proof
