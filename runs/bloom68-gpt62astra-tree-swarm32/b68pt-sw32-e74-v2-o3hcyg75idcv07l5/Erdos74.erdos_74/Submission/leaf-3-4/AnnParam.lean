import Submission.AnnLayer

/-! ## A function tending to infinity too slowly to allow infinite chromatic number -/

namespace E74.Ann
open Filter
variable {V : Type*}

def cutoff (i : ℕ) := max (treeBound (scale i) i) i

def slow (n : ℕ) := Nat.find (show ∃ i, n ≤ cutoff i from ⟨n, Nat.le_max_right ..⟩)

theorem slow_tendsto : Tendsto slow atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro k
  refine ⟨(∑ i ∈ Finset.range k, cutoff i) + 1, fun n hn => ?_⟩
  by_contra! ht
  have he := Finset.single_le_sum (fun (i : ℕ) (_hi : i ∈ Finset.range k) => Nat.zero_le (cutoff i)) (Finset.mem_range.mpr ht)
  have hn' : n ≤ cutoff (slow n) := Nat.find_spec (p := fun i => n ≤ cutoff i) _
  omega

theorem four_of_local (G : SimpleGraph V) (h : ∀ W : Finset V, Repair G W (slow W.card)) :
    G.Colorable 4 := by
  classical
  have unif (i : ℕ) := uniform_patch G (scale i) i (fun T ht => by
    obtain ⟨e, he, hp⟩ := h T
    have hti : T.card ≤ cutoff i := ht.trans (Nat.le_max_left ..)
    exact ⟨e, he.trans (Nat.find_min' _ hti), hp⟩)
  choose B hb hu using unif
  exact from_uniform G B hb hu

end E74.Ann
