import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Tactic

/-! Ordered edge masses and fixed-size subsampling for regularization. -/

namespace E571Work.Densify
open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

open Classical in
noncomputable def wt (u v : V) : ℝ := if G.Adj u v then 1 else 0

noncomputable def mass (A B : Finset V) : ℝ := ∑ u ∈ A, ∑ v ∈ B, wt G u v

lemma wt_comm (u v : V) : wt G u v = wt G v u := by
  by_cases h : G.Adj u v
  · simp [wt, h, h.symm]
  · simp [wt, h, mt Adj.symm h]
lemma wt_nonneg (u v : V) : 0 ≤ wt G u v := by unfold wt; split <;> norm_num
lemma wt_le_one (u v : V) : wt G u v ≤ 1 := by unfold wt; split <;> norm_num
@[simp] lemma wt_self (u : V) : wt G u u = 0 := by simp [wt]

lemma mass_comm (A B : Finset V) : mass G A B = mass G B A := by
  unfold mass; rw [sum_comm]; exact sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ wt_comm G u v

lemma mass_univ [Fintype V] [DecidableRel G.Adj] :
    mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  classical
  have deg (u : V) : ∑ v : V, wt G u v = (G.degree u : ℝ) := by
    calc
      _ = ∑ v : V, if G.Adj u v then (1:ℝ) else 0 := sum_congr rfl fun v _ ↦ by
        by_cases h : G.Adj u v <;> simp [wt, h]
      _ = _ := by rw [sum_boole, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]
  rw [mass, show (∑ u : V, ∑ v : V, wt G u v) = ∑ u : V, (G.degree u : ℝ) from
    sum_congr rfl fun u _ ↦ deg u]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

open Classical in
noncomputable def nb (A : Finset V) (v : V) := A.filter (G.Adj v)

lemma nb_sub (A : Finset V) (v : V) : nb G A v ⊆ A := by classical exact filter_subset _ _
lemma mem_nb {A : Finset V} {u v : V} : u ∈ nb G A v ↔ u ∈ A ∧ G.Adj v u := by classical exact mem_filter

lemma card_nb (A : Finset V) (v : V) : ((nb G A v).card : ℝ) = ∑ u ∈ A, wt G v u := by
  classical simp [wt, nb]

/-- Subsample exactly `k` elements without decreasing an average lower
 bound. Either all terms meet the target, or a below-target term can go. -/
lemma select_mean {ι : Type*} (s : Finset ι) (f : ι → ℝ) (q : ℝ) (k : ℕ)
    (hk : k ≤ s.card) (h : q * s.card ≤ ∑ i ∈ s, f i) :
    ∃ t ⊆ s, t.card = k ∧ q * k ≤ ∑ i ∈ t, f i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases heq : k = s.card
    · exact ⟨s, Subset.rfl, heq.symm, by rwa [heq]⟩
    by_cases hall : ∀ i ∈ s, q ≤ f i
    · obtain ⟨t, hts, ht⟩ := exists_subset_card_eq hk
      exact ⟨t, hts, ht, by
        simpa [ht, mul_comm] using (sum_le_sum (s := t) (fun i hi ↦ hall i (hts hi)))⟩
    push Not at hall
    obtain ⟨i,hi,hbad⟩ := hall
    have hcard := card_erase_add_one hi
    have hcard' : ((s.erase i).card : ℝ) + 1 = s.card := by exact_mod_cast hcard
    obtain ⟨t, hts, ht, hq⟩ := ih _ (erase_ssubset hi) (by omega) (by
      have hs := sum_erase_add s f hi; nlinarith [congrArg (q * ·) hcard'])
    exact ⟨t, hts.trans (erase_subset ..), ht, hq⟩

end E571Work.Densify
