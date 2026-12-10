import FormalConjecturesUtil
/-! # Compactness for representation constraints -/
namespace Erdos66
open Filter AdditiveCombinatorics
open scoped Topology
lemma continuous_sumRep_bool (n : ℕ) :
    Continuous (fun b : ℕ → Bool => sumRep {i | b i = true} n) := by
  classical
  let s : Bool → ℕ := fun a => if a then 1 else 0
  have h (i : ℕ) : Continuous (fun b : ℕ → Bool => s (b i)) :=
    (continuous_of_discreteTopology (f := s)).comp (continuous_apply i)
  suffices ∀ b : ℕ → Bool, sumRep {i | b i = true} n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, s (b p.1) * s (b p.2) by
    simp_rw [this]
    exact continuous_finsetSum _ fun i _ => (h i.1).mul (h i.2)
  intro b
  simp only [sumRep, sumConv, Set.indicatorOne, Set.indicator, Set.mem_setOf, s]
theorem exists_sumRep_of_finite_prefix (P : ℕ → ℕ → Prop)
    (h : ∀ N : ℕ, ∃ A : Set ℕ, ∀ n ≤ N, P n (sumRep A n)) :
    ∃ A : Set ℕ, ∀ n, P n (sumRep A n) := by
  classical
  let U (n : ℕ) : Set (ℕ → Bool) := {b | P n (sumRep {i | b i = true} n)}
  have hcl (n : ℕ) : IsClosed (U n) :=
    (isClosed_discrete {j : ℕ | P n j}).preimage (continuous_sumRep_bool n)
  have hn : (⋂ n, U n).Nonempty := by
    apply CompactSpace.iInter_nonempty hcl
    intro T
    rcases h (T.sup id) with ⟨A, hA⟩
    let b : ℕ → Bool := fun i => decide (i ∈ A)
    have hb : {i | b i = true} = A := by ext; simp [b]
    refine ⟨b, Set.mem_iInter.mpr (fun i => Set.mem_iInter.mpr fun hi => ?_)⟩
    change P i (sumRep {j | b j = true} i)
    rw [hb]
    exact hA i (Finset.le_sup (f := id) hi)
  rcases hn with ⟨b,hb⟩
  exact ⟨{i | b i = true}, Set.mem_iInter.mp hb⟩
theorem exists_sumRep_tendsto_of_prefix (c : ℝ) (δ : ℕ → ℝ) (n₀ : ℕ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ N : ℕ, ∃ A : Set ℕ, ∀ n, n₀ ≤ n → n ≤ N →
      |(sumRep A n : ℝ) / Real.log n - c| ≤ δ n) :
    ∃ A : Set ℕ, Tendsto (fun n => (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨A, hA⟩ := exists_sumRep_of_finite_prefix
    (fun n r => n₀ ≤ n → |(r : ℝ) / Real.log n - c| ≤ δ n) (fun N => by
      rcases h N with ⟨A, hA⟩
      exact ⟨A, fun n hn h₀ => hA n h₀ hn⟩)
  refine ⟨A, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop n₀, (tendsto_order.mp hδ).2 ε hε] with n hn hδε
  simpa only [Real.dist_eq] using lt_of_le_of_lt (hA n hn) hδε
end Erdos66
