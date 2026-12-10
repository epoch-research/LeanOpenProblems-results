import Submission.HTPatchDefs713

/-! Bipartite pruning by maximization of the number of flags minus a charge for vertices.
The two vertex pools are independent even though their labels have the same type. -/
open Finset
open scoped Classical

namespace HTTrain713.Links
variable {V : Type*} [Fintype V]

noncomputable def flags (R : V → V → Prop) (X Y : Finset V) : ℕ :=
  ∑ x ∈ X, (Y.filter (R x)).card

omit [Fintype V] in
theorem flags_cols (R : V → V → Prop) (X Y : Finset V) :
    flags R X Y = ∑ y ∈ Y, (X.filter fun x => R x y).card := by
  simp only [flags, Finset.card_filter]
  exact Finset.sum_comm

theorem flags_univ (R : V → V → Prop) : flags R univ univ = (relset R).card := by
  simp only [relset, flags, Finset.card_filter, Fintype.sum_prod_type]

theorem prune (R : V → V → Prop) (d : ℝ) (hd : 0 ≤ d) :
    ∃ X Y : Finset V,
      (relset R).card - d * (2 * (Fintype.card V : ℝ)) ≤ (flags R X Y : ℝ) ∧
      (∀ x ∈ X, d ≤ ((Y.filter (R x)).card : ℝ)) ∧
      (∀ y ∈ Y, d ≤ ((X.filter fun x => R x y).card : ℝ)) := by
  classical
  let score (p : Finset V × Finset V) : ℝ :=
    flags R p.1 p.2 - d * (p.1.card + (p.2.card : ℝ))
  obtain ⟨⟨X, Y⟩, _, h⟩ := univ.exists_max_image score univ_nonempty
  have best (A B : Finset V) := h (A, B) (mem_univ _)
  change ∀ A B : Finset V, (flags R A B : ℝ) - d * (A.card + (B.card : ℝ)) ≤
    (flags R X Y : ℝ) - d * (X.card + (Y.card : ℝ)) at best
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · have hb := best univ univ
    rw [flags_univ] at hb
    simp only [card_univ] at hb
    have hnon : 0 ≤ d * (X.card + (Y.card : ℝ)) := by positivity
    linarith
  · intro x hx
    have hb := best (X.erase x) Y
    rw [cast_card_erase_of_mem hx] at hb
    have he : (flags R (X.erase x) Y : ℝ) + (Y.filter (R x)).card = flags R X Y := by
      exact_mod_cast X.sum_erase_add (fun z => (Y.filter (R z)).card) hx
    linarith
  · intro y hy
    have hb := best X (Y.erase y)
    rw [cast_card_erase_of_mem hy] at hb
    have he : (flags R X (Y.erase y) : ℝ) + (X.filter fun x => R x y).card = flags R X Y := by
      rw [flags_cols, flags_cols]
      exact_mod_cast Y.sum_erase_add (fun z => (X.filter fun x => R x z).card) hy
    linarith
end HTTrain713.Links
