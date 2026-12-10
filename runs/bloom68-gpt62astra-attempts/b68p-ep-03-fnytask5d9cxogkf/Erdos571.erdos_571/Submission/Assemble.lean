import Submission.Framework
import Submission.LightCounting

/-! # From bounds for diagrams to extremal numbers of finite bipartite graphs -/

namespace E571
open SimpleGraph

/-- The cut given by `c` retains exactly the edges joining different colors. -/
private abbrev cut {V : Type} (F : SimpleGraph V) (c : V → Bool) : SimpleGraph V :=
  F ⊓ (⊤ : SimpleGraph Bool).comap c

/-- Color the ordered edges. At least a quarter have their endpoints labeled in order,
and no two of these give the same unordered edge. Thus the cut retains at least half
of the original (unordered) edges. -/
private theorem exists_large_cut {V : Type} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] :
    ∃ c : V → Bool, F.edgeFinset.card ≤ 2 * (cut F c).edgeFinset.card := by
  let A := Finset.univ.filter (fun p : Bool → V => F.Adj (p false) (p true))
  have adj {p : Bool → V} (hp : p ∈ A) : F.Adj (p false) (p true) := (Finset.mem_filter.mp hp).2
  have hA : A.card = 2 * F.edgeFinset.card := by
    rw [F.two_mul_card_edgeFinset]
    exact Finset.card_equiv (Equiv.boolArrowEquivProd V) fun p => by simp [A]
  obtain ⟨c, S, hS, label, hcount⟩ :=
    Light.label_many A fun _ hp => Bool.injective_iff.mpr (adj hp).ne
  have hcut : S.card ≤ (cut F c).edgeFinset.card := by
    apply Finset.card_le_card_of_injOn (fun p : Bool → V => s(p false, p true))
    · intro p hp
      apply mem_edgeFinset.mpr
      refine ⟨adj (hS hp), ?_⟩
      change c (p false) ≠ c (p true)
      rw [label p hp false, label p hp true]
      decide
    · intro p hp q hq he
      rcases Sym2.eq_iff.mp he with ⟨h₀, h₁⟩ | ⟨h₀, _⟩
      · funext b
        cases b <;> assumption
      · exact (Bool.false_ne_true <|
          (label p hp false).symm.trans ((congrArg c h₀).trans (label q hq true))).elim
  have h : 2 * F.edgeFinset.card ≤ 4 * S.card := by simpa [hA] using hcount
  exact ⟨c, by omega⟩

/-- A placement preserves adjacency in either orientation, and embeds all vertices. -/
private theorem isContained_of_placed {H : Diagram} {V : Type} {G : SimpleGraph V} {c : V → Bool}
    (hp : Placed H G c) : H.graph ⊑ G := by
  obtain ⟨f, hf, _⟩ := hp
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro x y hxy
  rcases hxy.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact hf e
  · exact (hf e).symm

/-- A uniform placement threshold for bipartite hosts bounds the extremal number
on arbitrary hosts: pass to a spanning cut, losing at most a factor of two. -/
theorem upper_isBigO (H : Diagram) {d : ℝ} (hd : 0 ≤ d) (up : Upper H d) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (extremalNumber n H.graph : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 + d)) := by
  obtain ⟨C, hC, hup⟩ := up
  apply Asymptotics.IsBigO.of_bound (2 * C)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hpow : 1 ≤ (n : ℝ) ^ (1 + d) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn) (add_nonneg zero_le_one hd)
  rw [Real.norm_natCast, Real.norm_of_nonneg (zero_le_one.trans hpow),
    ← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg (V := Fin n) H.graph (by positivity)]
  intro F _ hfree
  obtain ⟨c, hc⟩ := exists_large_cut F
  -- Use the enumeration by adjacency, as in `Upper`, rather than by intersection.
  let _ : Fintype (cut F c).edgeSet := (cut F c).fintypeEdgeSet
  have hB : ((cut F c).edgeFinset.card : ℝ) ≤ C * (Fintype.card (Fin n) : ℝ) ^ (1 + d) := by
    apply le_of_not_gt
    intro h
    have hp := hup (cut F c) c (fun _ _ hxy => hxy.2) h
    exact hfree ((isContained_of_placed hp).mono_right inf_le_left)
  calc
    _ ≤ 2 * ((cut F c).edgeFinset.card : ℝ) := by exact_mod_cast hc
    _ ≤ 2 * (C * (Fintype.card (Fin n) : ℝ) ^ (1 + d)) := by gcongr
    _ = _ := (mul_assoc ..).symm

/-- Transport the diagram to a graph on `Fin q`. Isomorphism preserves both its
bipartite coloring and its extremal numbers, so the two bounds give the witness. -/
theorem witness_of_bounds (H : Diagram) {α : ℚ} {d : ℝ} (had : (α : ℝ) = 1 + d)
    (hd : 0 ≤ d) (up : Upper H d)
    (lo : Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (n : ℝ) ^ (1 + d))
      (fun n : ℕ => (extremalNumber n H.graph : ℝ))) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  let e := Fintype.equivFin H.V
  let i := Iso.map e H.graph
  refine ⟨Fintype.card H.V, H.graph.map e, (colorable_congr i).mp ?_, ?_⟩
  · have proper : Proper H.graph H.side := by
      intro x y h
      rcases h.2 with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ <;> simp [H.side_l, H.side_r]
    exact ⟨Coloring.mk (finTwoEquiv.symm ∘ H.side) fun h => finTwoEquiv.symm.injective.ne (proper h)⟩
  · simpa only [had, extremalNumber_congr_right i.symm] using (upper_isBigO H hd up).antisymm lo

end E571
