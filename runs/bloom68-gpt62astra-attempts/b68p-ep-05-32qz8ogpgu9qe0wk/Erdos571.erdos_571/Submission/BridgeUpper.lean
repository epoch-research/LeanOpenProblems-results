import Submission.Common

/-! From forcing a colored model to the ordinary extremal upper bound. -/

namespace Ex571
open SimpleGraph Finset Filter Asymptotics
noncomputable section

/-- The template coloring is consistent on shared roots and on every petal. -/
theorem power_bip (T : Tpl) (t : ℕ) : (T.power t).IsBipartite := by
  have hinc (i : Fin t) (x : T.R ⊕ T.I) : T.pc (T.inc i x) = T.col x := by
    cases x <;> rfl
  have hc : Proper (T.power t) T.pc := by
    rintro u v ⟨_, ⟨i, e, rfl, rfl⟩ | ⟨i, e, rfl, rfl⟩⟩ <;> simp [hinc, T.clo, T.chi]
  exact (Coloring.mk (G := T.power t) T.pc (fun h => hc h)).colorable

/-- Forgetting the color data in a `Seen` witness leaves an injective graph homomorphism.
The edge list in `fromRel` can occur in either orientation. -/
theorem Tpl.Seen.isContained {T : Tpl} {t : ℕ} {V : Type} {G : SimpleGraph V} {c : V → Bool}
    (h : T.Seen t G c) : T.power t ⊑ G := by
  obtain ⟨f, _, _, hf⟩ := h
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  rintro u v ⟨_, ⟨i, e, rfl, rfl⟩ | ⟨i, e, rfl, rfl⟩⟩
  · exact hf i e
  · exact (hf i e).symm

private def cut {V : Type} (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V :=
  G ⊓ (⊤ : SimpleGraph Bool).comap c

open scoped Classical in
/-- Flipping the bit at `u` exchanges colorings which cut `uv` with those which don't. -/
private lemma half_colorings {V : Type} [Fintype V] {u v : V} (huv : u ≠ v) :
    2 * #((univ : Finset (V → Bool)).filter fun c => c u ≠ c v) = Fintype.card (V → Bool) := by
  let flip (c : V → Bool) (w : V) := if w = u then !(c w) else c w
  have hinv : Function.Involutive flip := by
    intro c
    funext w
    by_cases hw : w = u <;> simp [flip, hw]
  have heq : #((univ : Finset (V → Bool)).filter fun c => c u ≠ c v) =
      #((univ : Finset (V → Bool)).filter fun c => ¬ c u ≠ c v) := by
    apply Finset.card_equiv (hinv.toPerm flip)
    intro c
    simp only [mem_filter, mem_univ, true_and, not_not, Function.Involutive.coe_toPerm]
    simp only [flip, if_pos rfl, if_neg huv.symm]
    cases c u <;> cases c v <;> decide
  simpa only [← heq, ← two_mul, card_univ] using
    (Finset.card_filter_add_card_filter_not (s := univ) (fun c : V → Bool => c u ≠ c v))

open scoped Classical in
/-- Averaging all cuts of a finite graph keeps at least half its edges in one cut. -/
private theorem exists_half_cut {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : V → Bool, #G.edgeFinset ≤ 2 * #(cut G c).edgeFinset := by
  let r (c : V → Bool) (e : Sym2 V) := e ∈ (cut G c).edgeSet
  have above (c : V → Bool) : G.edgeFinset.bipartiteAbove r c = (cut G c).edgeFinset := by
    ext e
    simp only [mem_bipartiteAbove, mem_edgeFinset, r]
    exact and_iff_right_of_imp fun he => edgeSet_mono (show cut G c ≤ G from inf_le_left) he
  have below (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      2 * #((univ : Finset (V → Bool)).bipartiteBelow r e) = Fintype.card (V → Bool) := by
    induction e using Sym2.inductionOn with
    | hf u v =>
      have huv : G.Adj u v := (G.mem_edgeFinset.mp he)
      simpa [bipartiteBelow, r, mem_edgeSet, cut, huv] using half_colorings huv.ne
  have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    (s := (univ : Finset (V → Bool))) (t := G.edgeFinset)
  simp_rw [above] at dc
  have avg : (∑ _ : V → Bool, #G.edgeFinset) = ∑ c : V → Bool, 2 * #(cut G c).edgeFinset := calc
    _ = ∑ _ ∈ G.edgeFinset, Fintype.card (V → Bool) := by simp [mul_comm]
    _ = ∑ e ∈ G.edgeFinset, 2 * #(univ.bipartiteBelow r e) :=
      sum_congr rfl fun e he => (below e he).symm
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, dc]
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty avg.le
  exact ⟨c, hc⟩

/-- A graph with more than twice the forcing threshold already contains the power. -/
theorem forces_upper (T : Tpl) (t : ℕ) (s : ℝ) (h : Forces T t s) :
    (fun n : ℕ => (extremalNumber n (T.power t) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 + s)) := by
  classical
  obtain ⟨C, hC, force⟩ := h
  apply IsBigO.of_bound (2 * C)
  apply Filter.Eventually.of_forall
  intro n
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have hn : 0 ≤ 2 * C * (n : ℝ) ^ (1 + s) := by positivity
  suffices hle : (extremalNumber (Fintype.card (Fin n)) (T.power t) : ℝ) ≤ _ by simpa using hle
  apply (extremalNumber_le_iff_of_nonneg (T.power t) hn).2
  intro G inst hfree
  obtain ⟨c, hc⟩ := exists_half_cut G
  have hcut : Proper (cut G c) c := fun _ _ hxy => hxy.2
  have he : (#(cut G c).edgeFinset : ℝ) ≤ C * (Fintype.card (Fin n) : ℝ) ^ (1 + s) := by
    apply le_of_not_gt
    intro hd
    exact hfree ((force (cut G c) c hcut hd).isContained.mono_right inf_le_left)
  rw [Fintype.card_fin] at he
  have hcr : (#G.edgeFinset : ℝ) ≤ 2 * (#(cut G c).edgeFinset : ℝ) := by exact_mod_cast hc
  linarith

end
end Ex571
