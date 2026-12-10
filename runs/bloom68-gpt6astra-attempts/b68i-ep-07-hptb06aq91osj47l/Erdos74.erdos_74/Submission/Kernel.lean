import Submission.KernelEnlarge

/-!
# Bounded-radius actual induced-subgraph kernel

For a graph whose binary defects have endpoints in a bounded terminal set, and
whose proper-edge graph has bounded radius from that set, a uniformly bounded
induced subgraph preserves the bipartization budget up to any fixed threshold.

The bound is deliberately large. At each step, retain one short obstruction
path for each coloring of the previously retained vertices. Every coloring of
the enlarged induced graph then incurs an additional ordered defect, unless
the whole graph already admits a coloring of the previous budget.
-/

namespace E74

open SimpleGraph
universe u

namespace Kernel

/-- A uniform bound for the successive finite-coloring enlargements. -/
def radiusBound (s D : ℕ) : ℕ → ℕ
  | 0 => s
  | k + 1 => radiusBound s D k +
      2 ^ radiusBound s D k * ((2 * D + 1) * (s + 2 * k + 1) + 1)

lemma radiusBound_mono (s D : ℕ) : Monotone (radiusBound s D) := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [radiusBound]
  exact Nat.le_add_right _ _

/-- The stronger, terminal-containing lower-budget witness used in the main theorem. -/
lemma lower_witness (s D k : ℕ) {V : Type u} [Finite V]
    (G : SimpleGraph V) (p : V → Bool) (S : Finset V)
    (hs : S.card ≤ s)
    (hdef : ∀ ⦃x y⦄, G.Adj x y → p x = p y → x ∈ S)
    (cover : ∀ v : V, ∃ t : V, t ∈ S ∧ ∃ w : (goodGraph G p).Walk v t, w.length ≤ D)
    (hk : k ≤ beta G) :
    ∃ T : Finset V, S ⊆ T ∧ T.card ≤ radiusBound s D k ∧
      k ≤ beta (G.induce (T : Set V)) := by
  revert hk
  induction k with
  | zero =>
    intro _
    exact ⟨S,Finset.Subset.refl S,hs,Nat.zero_le _⟩
  | succ k ih =>
    intro hk
    obtain ⟨T,hST,hcard,hbeta⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨U,hTU,hU,hbudget⟩ := enlarge G p S T s D k hs hST hdef cover hbeta hk
    refine ⟨U,hST.trans hTU,?_,hbudget⟩
    apply hU.trans
    exact Nat.add_le_add hcard
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcard))

end Kernel

/-- A bounded-radius proper-edge core has a uniformly bounded **actual induced
subgraph** preserving any prescribed capped ordered-defect budget. -/
theorem bounded_radius_kernel (s D k : ℕ) : ∃ N : ℕ,
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (p : V → Bool) (S : Finset V),
      S.card ≤ s →
      (∀ ⦃x y⦄, G.Adj x y → p x = p y → x ∈ S) →
      (∀ v : V, ∃ t : V, t ∈ S ∧ ∃ w : (goodGraph G p).Walk v t, w.length ≤ D) →
      ∃ T : Finset V, T.card ≤ N ∧ min (beta G) k ≤ beta (G.induce (T : Set V)) := by
  refine ⟨Kernel.radiusBound s D k, ?_⟩
  intro V _ G p S hs hdef cover
  obtain ⟨T,_,hcard,hbeta⟩ := Kernel.lower_witness s D (min (beta G) k)
    G p S hs hdef cover (Nat.min_le_left _ _)
  exact ⟨T,hcard.trans (Kernel.radiusBound_mono s D (Nat.min_le_right _ _)),hbeta⟩

end E74
