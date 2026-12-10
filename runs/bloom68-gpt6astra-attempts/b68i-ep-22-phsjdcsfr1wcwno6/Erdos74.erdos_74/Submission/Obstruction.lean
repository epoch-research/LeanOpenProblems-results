import Submission.IsolatedDefects
import Submission.CutCertificate

/-!
# A uniform obstruction and a divergent counterbudget

Every finite graph which is not three-colorable has a supported subgraph whose
vertex count is bounded by a function of its own minimum number of bad binary
edges. Inverting a monotone envelope of that function gives a budget tending
to infinity which every such obstruction violates.
-/

namespace E74
open SimpleGraph

/-- A finite envelope; no quantitative estimate on its growth is needed. -/
def weakKernelBound (b : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2 * b + 1),
    ∑ s ∈ Finset.range (2 * k + 1), certificateBound s (radius k) b

/-- The bound uses the frustration of the returned graph, not that of the
original graph. Isolated ambient vertices are not included in its support. -/
theorem finite_obstruction {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ¬ G.Colorable 3) :
    ∃ (H : SimpleGraph V) (T : Finset V), H ≤ G ∧
      (∀ v w, H.Adj v w → v ∈ T ∧ w ∈ T) ∧
      2 ≤ beta H ∧ T.card ≤ weakKernelBound (beta H) := by
  obtain ⟨P, c, S, k, hPG, ht, htk, hkt, hS, hends, hradius⟩ :=
    local_obstruction G hG
  obtain ⟨H, T, hHP, hsupport, hbeta, hcard⟩ :=
    small_certificate P c S (radius k) hends hradius
  refine ⟨H, T, hHP.trans hPG, hsupport, by omega, ?_⟩
  rw [hbeta]
  apply hcard.trans
  have hs_mem : S.card ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
  have hk_mem : k ∈ Finset.range (2 * beta P + 1) := Finset.mem_range.mpr (by omega)
  calc
    certificateBound S.card (radius k) (beta P) ≤
        ∑ s ∈ Finset.range (2 * k + 1), certificateBound s (radius k) (beta P) :=
      Finset.single_le_sum (f := fun s => certificateBound s (radius k) (beta P))
        (fun _ _ => Nat.zero_le _) hs_mem
    _ ≤ weakKernelBound (beta P) := by
      unfold weakKernelBound
      exact Finset.single_le_sum
        (f := fun k => ∑ s ∈ Finset.range (2 * k + 1), certificateBound s (radius k) (beta P))
        (fun _ _ => Nat.zero_le _) hk_mem

/-- A monotone envelope, large enough at `k` for all obstructions of
frustration at most `k+1`. -/
def threshold (k : ℕ) : ℕ :=
  k + 1 + ∑ j ∈ Finset.range (k + 2), weakKernelBound j

theorem threshold_mono : Monotone threshold := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [threshold, Finset.sum_range_succ]
  omega

theorem budget_exists (n : ℕ) : ∃ k : ℕ, n ≤ threshold k := by
  refine ⟨n, ?_⟩
  unfold threshold
  omega

/-- The least index whose envelope reaches the requested number of vertices. -/
noncomputable def counterbudget (n : ℕ) : ℕ := Nat.find (budget_exists n)

theorem counterbudget_spec (n : ℕ) : n ≤ threshold (counterbudget n) :=
  Nat.find_spec (budget_exists n)

theorem counterbudget_tendsto :
    Filter.Tendsto counterbudget Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro b
  refine ⟨threshold b + 1, ?_⟩
  intro n hn
  by_contra h
  have hb : counterbudget n ≤ b := by omega
  have hs := counterbudget_spec n
  have hm := threshold_mono hb
  omega

/-- Every supported obstruction violates the counterbudget at its own size. -/
theorem counterbudget_lt {n b : ℕ} (hb : 2 ≤ b)
    (hn : n ≤ weakKernelBound b) : counterbudget n < b := by
  have hmem : b ∈ Finset.range (b - 1 + 2) := Finset.mem_range.mpr (by omega)
  have hsum : weakKernelBound b ≤
      ∑ j ∈ Finset.range (b - 1 + 2), weakKernelBound j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  have hth : n ≤ threshold (b - 1) := by unfold threshold; omega
  have hmin : counterbudget n ≤ b - 1 := Nat.find_min' (budget_exists n) hth
  omega

end E74
