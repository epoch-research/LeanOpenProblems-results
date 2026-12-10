import Submission.Parts.Pattern
import Submission.Parts.RegularCount

/-! Passing from colored bipartite hosts to the ordinary extremal number. -/
namespace ET.Regular
open Finset
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Greedily add vertices to a cut, putting the new vertex opposite the larger
of its two neighbor sets. The cut catches at least half of the unoriented edges. -/
private lemma partition_cut [DecidableEq V] (s : Finset V) :
    ∃ x y : Finset V, x ∪ y = s ∧ Disjoint x y ∧ mass G s s ≤ 4 * mass G x y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simp⟩
  | insert v s hv ih =>
    have ho : ∃ x y : Finset V, x ∪ y = s ∧ Disjoint x y ∧ mass G s s ≤ 4 * mass G x y ∧
        degIn G v x ≤ degIn G v y := by
      obtain ⟨x, y, hxy, hd, hm⟩ := ih
      rcases le_total (degIn G v x) (degIn G v y) with h | h
      · exact ⟨x, y, hxy, hd, hm, h⟩
      · exact ⟨y, x, (union_comm _ _).trans hxy, hd.symm, by rwa [mass_comm G y x], h⟩
    obtain ⟨x, y, hxy, hd, hm, hdeg⟩ := ho
    have hvx : v ∉ x := fun h => hv (hxy ▸ mem_union_left y h)
    have hvy : v ∉ y := fun h => hv (hxy ▸ mem_union_right x h)
    have hsum : degIn G v s = degIn G v x + degIn G v y := by
      rw [← hxy]; unfold degIn
      rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
    refine ⟨insert v x, y, by rw [insert_union, hxy], disjoint_insert_left.mpr ⟨hvy, hd⟩, ?_⟩
    rw [mass_insert_self G hv, mass_insert G hvx, hsum, Nat.cast_add]
    linarith only [hm, show (degIn G v x : ℝ) ≤ degIn G v y by exact_mod_cast hdeg]

/-- Delete monochromatic edges, keeping the vertex set (including isolates). -/
abbrev cutGraph (c : V → Bool) := G ⊓ SimpleGraph.comap c (⊤ : SimpleGraph Bool)

lemma large_cut [Fintype V] : ∃ c : V → Bool,
    (G.edgeFinset.card : ℝ) ≤ 2 * (cutGraph G c).edgeFinset.card := by
  classical
  obtain ⟨x, y, hxy, hd, hcut⟩ := partition_cut G univ
  let c (v : V) := decide (v ∈ x)
  let H := cutGraph G c
  have hs : mass G x y = mass H x y := by
    apply congrArg (fun t : Finset (V × V) => (t.card : ℝ))
    ext p
    rw [SimpleGraph.mem_interedges_iff, SimpleGraph.mem_interedges_iff]
    refine ⟨fun h => ⟨h.1, h.2.1, h.2.2, ?_⟩, fun h => ⟨h.1, h.2.1, h.2.2.1⟩⟩
    change decide (p.1 ∈ x) ≠ decide (p.2 ∈ x)
    simp [h.1, disjoint_right.mp hd h.2.1]
  have hn := mass_union H hd univ
  rw [hxy, mass_univ] at hn
  have h₁ := mass_mono H (Subset.rfl : x ⊆ x) (subset_univ y)
  have h₂ := mass_mono H (Subset.rfl : y ⊆ y) (subset_univ x)
  rw [mass_comm H y x] at h₂
  rw [mass_univ, hs] at hcut
  exact ⟨c, by linarith only [h₁, h₂, hn, hcut]⟩

end ET.Regular
namespace ET

/-- Forgetting the color constraint of an occurrence gives ordinary subgraph containment. -/
theorem Pat.Occurs.isContained {P : Pat} {t : ℕ} {V : Type} {G : SimpleGraph V} {c : V → Bool}
    (h : P.Occurs t G c) : (P.graph t).IsContained G := by
  obtain ⟨f, _, _, hf⟩ := h
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro u v huv
  rcases huv.2 with ⟨i, e, rfl, rfl⟩ | ⟨i, e, rfl, rfl⟩
  · exact hf i e
  · exact (hf i e).symm

/-- The colored bipartite-host bound implies the usual extremal upper bound.
Only a factor of two is lost in passing to a bipartite spanning subgraph. -/
theorem upper_bigO (P : Pat) {g : ℝ} (hg : 0 ≤ g) (h : P.Upper g) (t : ℕ) (ht : 0 < t) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (SimpleGraph.extremalNumber n (P.graph t) : ℝ))
      (fun n : ℕ => (n : ℝ)^(1+g)) := by
  classical
  obtain ⟨C, hC, hforce⟩ := h t ht
  apply Asymptotics.IsBigO.of_bound (2*C)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hp := Real.one_le_rpow (show (1 : ℝ) ≤ n by exact_mod_cast hn) (add_nonneg zero_le_one hg)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (zero_le_one.trans hp),
    ← Fintype.card_fin n, SimpleGraph.extremalNumber_le_iff_of_nonneg _ (by positivity)]
  intro G _ hfree
  obtain ⟨c, hc⟩ := Regular.large_cut G
  let H := Regular.cutGraph G c
  have he : (H.edgeFinset.card : ℝ) ≤ C * (Fintype.card (Fin n) : ℝ)^(1+g) := by
    apply le_of_not_gt
    intro hgt
    have ho := hforce H c (fun {_ _} h' => h'.2) (by convert! hgt)
    exact hfree (ho.isContained.trans (SimpleGraph.IsContained.of_le (show H ≤ G from inf_le_left)))
  have hc' : (G.edgeFinset.card : ℝ) ≤ 2 * H.edgeFinset.card := by convert! hc
  linarith only [hc', he]

end ET
