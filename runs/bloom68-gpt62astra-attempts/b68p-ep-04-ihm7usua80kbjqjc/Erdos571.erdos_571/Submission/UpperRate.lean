import Submission.Core

/-! # Passing from colored upper bounds to extremal numbers

We keep just the edges crossing a Boolean coloring of the host. Averaging over all
colorings gives a spanning cut with at least half the edges, without changing the
vertex type on which a copy must be injective.
-/

namespace E571

open SimpleGraph Finset Fintype

/-- The specified sides of a shape give a proper two-coloring. -/
theorem shape_isBipartite (S : Shape) : S.graph.IsBipartite := by
  refine ⟨Coloring.mk (fun v => finTwoEquiv.symm (S.side v)) ?_⟩
  intro v w hvw
  apply finTwoEquiv.symm.injective.ne
  rcases hvw with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;> simp [S.left_side, S.right_side]

open scoped Classical in
/-- Flipping the color at `w` interchanges colorings that agree at `v,w` with
those that disagree. -/
private theorem half_colorings {V : Type} [Fintype V] {v w : V} (h : v ≠ w) :
    2 * (univ.filter (fun c : V → Bool => c v ≠ c w)).card = card (V → Bool) := by
  classical
  let flip : Equiv.Perm (V → Bool) := Equiv.piCongrRight fun x =>
    if x = w then Equiv.boolNot else Equiv.refl Bool
  have hswap : (univ.filter (fun c : V → Bool => c v = c w)).card =
      (univ.filter (fun c : V → Bool => c v ≠ c w)).card := by
    apply Finset.card_equiv flip
    intro c
    simp [flip, h]
  simpa only [hswap, ← two_mul, card_univ] using
    (univ.card_filter_add_card_filter_not (fun c : V → Bool => c v = c w))

open scoped Classical in
/-- Some spanning cut keeps at least half the edges of a finite simple graph. -/
private theorem exists_large_cut {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (H : SimpleGraph V) (c : V → Bool), H ≤ G ∧ Proper H c ∧
      G.edgeFinset.card ≤ 2 * H.edgeFinset.card := by
  classical
  let H (c : V → Bool) := G ⊓ (completeGraph Bool).comap c
  -- Count incidences between colorings and the edges they cut.
  let r (c : V → Bool) (p : Sym2 V) := p ∈ (H c).edgeFinset
  have hrow (c : V → Bool) : G.edgeFinset.bipartiteAbove r c = (H c).edgeFinset := by
    ext p
    constructor
    · exact fun hp => ((mem_bipartiteAbove r).mp hp).2
    · intro hp
      exact (mem_bipartiteAbove r).mpr ⟨edgeFinset_mono (show H c ≤ G from inf_le_left) hp, hp⟩
  have hcol (p : Sym2 V) (hp : p ∈ G.edgeFinset) :
      2 * (univ.bipartiteBelow r p).card = card (V → Bool) := by
    induction p using Sym2.ind with | h v w =>
    have hvw : G.Adj v w := mem_edgeFinset.mp hp
    have hiff (c : V → Bool) : r c s(v, w) ↔ c v ≠ c w := by
      change s(v, w) ∈ (H c).edgeFinset ↔ _
      rw [mem_edgeFinset, mem_edgeSet]
      exact and_iff_right hvw
    simpa only [bipartiteBelow, hiff] using half_colorings hvw.ne
  have htotal := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := univ) (t := G.edgeFinset) r
  simp only [hrow] at htotal
  have havg : (∑ _c : V → Bool, G.edgeFinset.card) =
      ∑ c : V → Bool, 2 * (H c).edgeFinset.card := by
    rw [← Finset.mul_sum, htotal, Finset.mul_sum, Finset.sum_congr rfl hcol]
    simp [Nat.mul_comm]
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty havg.le
  refine ⟨H c, c, inf_le_left, fun {_ _} h => h.2, ?_⟩
  convert! hc

/-- Forgetting a fitted copy's colors keeps its injective vertex map. -/
theorem Fits.isContained {S : Shape} {V : Type} {G : SimpleGraph V} {c : V → Bool}
    (h : Fits S G c) : S.graph.IsContained G := by
  obtain ⟨f, _, _, hf⟩ := h
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  rintro v w (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
  · exact hf i
  · exact (hf i).symm

open Asymptotics Filter

/-- A colored-host threshold `C` gives an ordinary extremal bound with
constant `2 * C`, since a spanning cut retains at least half the edges. -/
theorem upper_rate (S : Shape) (e : ℝ) :
    (he : 0 ≤ e) → (hU : Upper S e) →
    (fun n : ℕ => (SimpleGraph.extremalNumber n S.graph : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 + e)) := by
  classical
  intro _ hU -- The cut reduction itself works for every real exponent.
  obtain ⟨C, hC, h_upper⟩ := hU
  refine isBigO_iff.mpr ⟨2 * C, Eventually.of_forall fun n => ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← Fintype.card_fin n,
    extremalNumber_le_iff_of_nonneg S.graph (by positivity)]
  intro G _ hfree
  obtain ⟨H, c, hHG, hproper, hcut⟩ := exists_large_cut G
  have hsmall : (H.edgeFinset.card : ℝ) ≤ C * (card (Fin n) : ℝ) ^ (1 + e) := by
    apply le_of_not_gt
    intro h
    exact hfree ((h_upper H c hproper h).isContained.mono_right hHG)
  calc
    (G.edgeFinset.card : ℝ) ≤ 2 * H.edgeFinset.card := by exact_mod_cast hcut
    _ ≤ 2 * (C * (card (Fin n) : ℝ) ^ (1 + e)) := by gcongr
    _ = _ := by ring

end E571
