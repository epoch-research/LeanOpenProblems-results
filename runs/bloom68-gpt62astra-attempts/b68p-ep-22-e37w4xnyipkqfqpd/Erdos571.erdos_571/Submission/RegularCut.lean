import Submission.RegularBase

/-! A Boolean cut contains at least half the edges of a finite simple graph. -/
namespace E571
open Function Finset SimpleGraph
namespace Regular

abbrev cut {W : Type} (G : SimpleGraph W) (c : W → Bool) :=
  G.between {v | c v = true} {v | c v = false}

lemma cut_adj {W : Type} {G : SimpleGraph W} {c : W → Bool} {u v : W} :
    (cut G c).Adj u v ↔ G.Adj u v ∧ c u ≠ c v := by
  rw [cut, between_adj]
  change (G.Adj u v ∧ ((c u = true ∧ c v = false) ∨ (c u = false ∧ c v = true))) ↔ _
  cases c u <;> cases c v <;> simp

/-- Toggling the bit at one endpoint pairs the cuts crossing a given edge
with those not crossing it. -/
private lemma half_colors {W : Type} [Fintype W] [DecidableEq W] {u v : W} (huv : u ≠ v) :
    2 * (univ.filter (fun c : W → Bool => c u ≠ c v)).card = Fintype.card (W → Bool) := by
  let p := fun c : W → Bool => c u ≠ c v
  let flip := fun c : W → Bool => Function.update c u (!(c u))
  have hflip (c) : p (flip c) ↔ ¬ p c := by
    dsimp [p, flip]
    rw [Function.update_self, Function.update_of_ne huv.symm]
    cases c u <;> cases c v <;> decide
  have hinv (c) : flip (flip c) = c := by simp [flip]
  have h : (univ.filter p).card = (univ.filter (fun c => ¬ p c)).card := by
    apply card_bij' (fun c _ => flip c) (fun c _ => flip c)
    · intro c hc; exact mem_filter.mpr ⟨mem_univ _, fun hh => (hflip c).mp hh (mem_filter.mp hc).2⟩
    · intro c hc; exact mem_filter.mpr ⟨mem_univ _, (hflip c).mpr (mem_filter.mp hc).2⟩
    · intro c _; exact hinv c
    · intro c _; exact hinv c
  have hh := card_filter_add_card_filter_not (s := univ) p
  rw [← h] at hh
  simpa only [two_mul, card_univ] using hh

end Regular

/-- Some two-coloring retains at least half the edges between its two parts. -/
theorem bipartite_extraction (W : Type) [Fintype W] (G : SimpleGraph W) :
    ∃ c : W → Bool, edges G ≤ 2 * edges (G.between {v | c v = true} {v | c v = false}) := by
  classical
  let r (c : W → Bool) (e : Sym2 W) := e ∈ (Regular.cut G c).edgeFinset
  have habove (c) : (bipartiteAbove r G.edgeFinset c).card = edges (Regular.cut G c) := by
    rw [Regular.edges_eq]
    congr 1
    ext e
    change e ∈ G.edgeFinset.filter (fun e => e ∈ (Regular.cut G c).edgeFinset) ↔ _
    rw [mem_filter, and_iff_right_of_imp]
    exact fun he => (edgeFinset_subset_edgeFinset (G₁ := Regular.cut G c) (G₂ := G)).mpr between_le he
  have hbelow (e) : e ∈ G.edgeFinset → 2 * (bipartiteBelow r univ e).card = Fintype.card (W → Bool) := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro h
      have hadj : G.Adj u v := by simpa using h
      have hset : bipartiteBelow r univ s(u,v) = univ.filter (fun c : W → Bool => c u ≠ c v) := by
        ext c
        simp [r, Regular.cut_adj, hadj]
      rw [hset]; exact Regular.half_colors hadj.ne
  have hcount : ∑ c : W → Bool, 2 * edges (Regular.cut G c) = ∑ _c : W → Bool, edges G := by
    calc ∑ c : W → Bool, 2 * edges (Regular.cut G c) = 2 * ∑ c : W → Bool, (bipartiteAbove r G.edgeFinset c).card := by
           simp only [habove, mul_sum]
         _ = ∑ e ∈ G.edgeFinset, 2 * (bipartiteBelow r univ e).card := by
           rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_sum]
         _ = ∑ _e ∈ G.edgeFinset, Fintype.card (W → Bool) := sum_congr rfl hbelow
         _ = _ := by simp [Regular.edges_eq, mul_comm]
  obtain ⟨c,_,hc⟩ := exists_le_of_sum_le univ_nonempty hcount.ge
  exact ⟨c,hc⟩

end E571
