import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Bipartite almost-regular subgraphs

For any `x > 0`, take a maximum cut and maximize `e(S) / |S|^(1+x)` on the
induced subgraphs of the cut. The high-degree vertices cannot touch half the
edges: adjoin an equally sized subset of their complement, found by averaging.
After removing the high-degree vertices, prune low-degree vertices one at a time.
The resulting graph is a bipartite subgraph (not necessarily induced in the
original graph), so it inherits freeness for non-induced copies.
-/

namespace Erdos571Regularization

open Finset SimpleGraph
open scoped BigOperators Classical

set_option autoImplicit false

variable {V : Type*}

/-- The number of neighbors of `v` that are in `s`. The vertex `v` need not belong to `s`. -/
noncomputable def degreeOn (G : SimpleGraph V) (s : Finset V) (v : V) : ℕ :=
  (s.filter (G.Adj v)).card

theorem degreeOn_mono (G : SimpleGraph V) {s t : Finset V} (h : s ⊆ t) (v : V) :
    degreeOn G s v ≤ degreeOn G t v :=
  card_le_card (filter_subset_filter _ h)

@[simp] theorem degreeOn_empty (G : SimpleGraph V) (v : V) : degreeOn G ∅ v = 0 := by
  simp [degreeOn]

theorem degreeOn_union (G : SimpleGraph V) {s t : Finset V} (h : Disjoint s t) (v : V) :
    degreeOn G (s ∪ t) v = degreeOn G s v + degreeOn G t v := by
  simp only [degreeOn, filter_union]
  exact card_union_of_disjoint (h.mono (filter_subset (G.Adj v) s) (filter_subset (G.Adj v) t))

theorem degreeOn_insert_self (G : SimpleGraph V) (s : Finset V) (v : V) :
    degreeOn G (insert v s) v = degreeOn G s v := by
  simp [degreeOn, filter_insert]

theorem degreeOn_insert (G : SimpleGraph V) {s : Finset V} {v : V} (hv : v ∉ s) (u : V) :
    degreeOn G (insert v s) u = degreeOn G s u + if G.Adj u v then 1 else 0 := by
  by_cases h : G.Adj u v
  · simp [degreeOn, filter_insert, h, hv]
  · simp [degreeOn, filter_insert, h]

/-- The sum of degrees into `t` from `s` equals the sum of degrees in the other direction. -/
theorem sum_degreeOn_comm (G : SimpleGraph V) (s t : Finset V) :
    (∑ v ∈ s, degreeOn G t v) = ∑ v ∈ t, degreeOn G s v := by
  simp only [degreeOn, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun v _ ↦ sum_congr rfl (fun u _ ↦ by rw [G.adj_comm]))

variable [Fintype V]

/-- The number of edges with both endpoints in `s`. -/
noncomputable def edgesOn (G : SimpleGraph V) (s : Finset V) : ℕ :=
  (G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ s)).card

@[simp] theorem edgesOn_univ (G : SimpleGraph V) :
    edgesOn G univ = G.edgeFinset.card := by simp [edgesOn]

@[simp] theorem edgesOn_empty (G : SimpleGraph V) : edgesOn G ∅ = 0 := by
  simp [edgesOn, Finset.subset_empty]

theorem edgesOn_mono (G : SimpleGraph V) {s t : Finset V} (h : s ⊆ t) :
    edgesOn G s ≤ edgesOn G t :=
  card_le_card (fun _ he ↦ mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans h⟩)

theorem edgesOn_eq_card_induce (G : SimpleGraph V) (s : Finset V) :
    edgesOn G s = (G.induce (s : Set V)).edgeFinset.card :=
  G.card_filter_edgeFinset_toFinset_subset s

omit [Fintype V] in
theorem degreeOn_eq_degree_induce (G : SimpleGraph V) (s : Finset V) (v : (s : Set V)) :
    degreeOn G s v = (G.induce (s : Set V)).degree v := by
  rw [← card_neighborFinset_eq_degree, degreeOn]
  symm
  refine card_bij (fun w _ ↦ w.val) ?_ ?_ ?_
  · intro w hw
    exact mem_filter.mpr ⟨w.property, (mem_neighborFinset (G.induce (s : Set V)) v w).mp hw⟩
  · exact fun _ _ _ _ h ↦ Subtype.ext h
  · intro w hw
    exact ⟨⟨w, (mem_filter.mp hw).1⟩, (mem_neighborFinset _ _ _).mpr (mem_filter.mp hw).2, rfl⟩

omit [Fintype V] in
theorem degree_eq_nat_card (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = Nat.card (G.neighborSet v) := by
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

theorem degreeOn_univ (G : SimpleGraph V) (v : V) : degreeOn G univ v = G.degree v := by
  rw [← card_neighborFinset_eq_degree, degreeOn]
  congr 1
  ext w
  simp

/-- The increase in the number of edges when adding a vertex is its degree into the old set. -/
theorem edgesOn_insert (G : SimpleGraph V) {s : Finset V} {v : V} (hv : v ∉ s) :
    edgesOn G (insert v s) = edgesOn G s + degreeOn G s v := by
  let E := G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ insert v s)
  have hn : E.filter (fun e ↦ v ∉ e) = G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ s) := by
    ext e
    simp only [E, mem_filter]
    constructor
    · rintro ⟨⟨he, hs⟩, hne⟩
      exact ⟨he, fun w hw ↦ (mem_insert.mp (hs hw)).resolve_left
        (fun h ↦ hne (h ▸ Sym2.mem_toFinset.mp hw))⟩
    · rintro ⟨he, hs⟩
      exact ⟨⟨he, hs.trans (subset_insert _ _)⟩, fun h ↦ hv (hs (Sym2.mem_toFinset.mpr h))⟩
  have hi : (E.filter (fun e ↦ v ∈ e)).card = degreeOn G s v := by
    rw [degreeOn]
    symm
    refine card_bij (fun w _ ↦ s(v, w)) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hw, hadj⟩ := mem_filter.mp hw
      simp [E, hadj, hw, Sym2.toFinset_mk_eq, insert_subset_iff]
    · intro w _ u _ h
      exact Sym2.congr_right.mp h
    · intro e he
      obtain ⟨hE, hve⟩ := mem_filter.mp he
      let w := Sym2.Mem.other hve
      have hw : s(v, w) = e := Sym2.other_spec hve
      have hadj : G.Adj v w := by
        have hem := (mem_filter.mp hE).1
        rwa [← hw, mem_edgeFinset, mem_edgeSet] at hem
      have hws : w ∈ s := (mem_insert.mp ((mem_filter.mp hE).2
        (Sym2.mem_toFinset.mpr (Sym2.other_mem hve)))).resolve_left hadj.ne.symm
      exact ⟨w, mem_filter.mpr ⟨hws, hadj⟩, hw⟩
  change E.card = _
  rw [← card_filter_add_card_filter_not (s := E) (fun e ↦ v ∈ e), hn, hi, add_comm]
  rfl

/-- Partition the induced edge count into the two internal counts and the crossing count. -/
theorem edgesOn_union (G : SimpleGraph V) {s t : Finset V} (h : Disjoint s t) :
    edgesOn G (s ∪ t) = edgesOn G s + edgesOn G t + ∑ v ∈ t, degreeOn G s v := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert v t hv ih =>
    obtain ⟨hvs, hd⟩ := disjoint_insert_right.mp h
    rw [union_insert, edgesOn_insert G (by simp [hvs, hv]), ih hd, edgesOn_insert G hv,
      sum_insert hv, degreeOn_union G hd]
    ac_rfl

/-- Handshaking on an induced subgraph, keeping its vertices in the ambient type. -/
theorem sum_degreeOn_eq_twice_edgesOn (G : SimpleGraph V) (s : Finset V) :
    ∑ v ∈ s, degreeOn G s v = 2 * edgesOn G s := by
  have h := (G.induce (s : Set V)).sum_degrees_eq_twice_card_edges
  rw [← edgesOn_eq_card_induce] at h
  rw [Finset.sum_subtype (p := fun v ↦ v ∈ (s : Set V)) s (fun _ ↦ Iff.rfl)]
  simpa only [degreeOn_eq_degree_induce] using h

section Averaging

variable {α : Type*}

/-- An averaging lemma for a uniform `k`-element subset: there is one whose
weight is at least `k / |t|` of the total weight. Cross-multiplication makes
this valid for the empty set as well. -/
theorem exists_subset_card_sum_ge (t : Finset α) (f : α → ℕ) {k : ℕ} (hk : k ≤ t.card) :
    ∃ b ⊆ t, b.card = k ∧ k * (∑ v ∈ t, f v) ≤ t.card * ∑ v ∈ b, f v := by
  by_cases hk0 : k = 0
  · subst k
    exact ⟨∅, empty_subset _, card_empty, by simp⟩
  have h1 : 1 ≤ k := by omega
  obtain ⟨b, hb, hmax⟩ := exists_max_image (t.powersetCard k) (fun s ↦ ∑ v ∈ s, f v)
    (powersetCard_nonempty.mpr hk)
  refine ⟨b, (mem_powersetCard.mp hb).1, (mem_powersetCard.mp hb).2, ?_⟩
  have hsum : ∑ s ∈ t.powersetCard k, ∑ v ∈ s, f v =
      (t.card - 1).choose (k - 1) * ∑ v ∈ t, f v := by
    have hrestrict (s : Finset α) (hs : s ∈ t.powersetCard k) :
        ∑ v ∈ s, f v = ∑ v ∈ t, if v ∈ s then f v else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hs).1]
    rw [sum_congr rfl hrestrict, sum_comm, mul_sum]
    apply sum_congr rfl
    intro v hv
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard := card_filter_powersetCard_subset {v} t k (singleton_subset_iff.mpr hv)
      (by simpa using h1)
    simpa using congrArg (· * f v) hcard
  have htotal : (t.card - 1).choose (k - 1) * (∑ v ∈ t, f v) ≤
      t.card.choose k * (∑ v ∈ b, f v) := by
    rw [← hsum]
    calc
      _ ≤ ∑ _ ∈ t.powersetCard k, ∑ v ∈ b, f v := sum_le_sum hmax
      _ = _ := by simp
  have hchoose : t.card.choose k * k = t.card * (t.card - 1).choose (k - 1) := by
    simpa using Nat.choose_mul (n := t.card) h1
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos hk)
  calc
    t.card.choose k * (k * ∑ v ∈ t, f v) =
        t.card * ((t.card - 1).choose (k - 1) * ∑ v ∈ t, f v) := by
      rw [← mul_assoc, hchoose, mul_assoc]
    _ ≤ t.card * (t.card.choose k * ∑ v ∈ b, f v) := Nat.mul_le_mul_left _ htotal
    _ = t.card.choose k * (t.card * ∑ v ∈ b, f v) := by ac_rfl

end Averaging

/-- A deterministic proof of the lower bound for a maximum cut. Insert each
vertex on the side opposite the larger of its two neighbor sets. -/
private theorem exists_cut_on (G : SimpleGraph V) (s : Finset V) :
    ∃ a b : Finset V, Disjoint a b ∧ a ∪ b = s ∧
      edgesOn G s ≤ 2 * ∑ v ∈ b, degreeOn G a v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simp⟩
  | @insert v s hv ih =>
    obtain ⟨a, b, hd, hab, he⟩ := ih
    have hva : v ∉ a := fun h ↦ hv (hab ▸ mem_union_left b h)
    have hvb : v ∉ b := fun h ↦ hv (hab ▸ mem_union_right a h)
    rw [edgesOn_insert G hv, ← hab, degreeOn_union G hd]
    rcases le_total (degreeOn G a v) (degreeOn G b v) with h | h
    · refine ⟨insert v a, b, disjoint_insert_left.mpr ⟨hvb, hd⟩, by rw [insert_union], ?_⟩
      rw [← sum_degreeOn_comm G (insert v a) b, sum_insert hva, sum_degreeOn_comm G a b, hab]
      omega
    · refine ⟨a, insert v b, disjoint_insert_right.mpr ⟨hva, hd⟩, by rw [union_insert], ?_⟩
      rw [sum_insert hvb, hab]
      omega

/-- The degree into the opposite part counts the edges of a bipartite cut once. -/
theorem card_edges_between (G : SimpleGraph V) {a b : Finset V} (h : Disjoint a b) :
    (G.between (a : Set V) (b : Set V)).edgeFinset.card = ∑ v ∈ b, degreeOn G a v := by
  let B := G.between (a : Set V) (b : Set V)
  have hb : B.IsBipartiteWith (a : Set V) (b : Set V) :=
    between_isBipartiteWith (Finset.disjoint_coe.mpr h)
  change B.edgeFinset.card = _
  rw [← isBipartiteWith_sum_degrees_eq_card_edges' hb]
  apply sum_congr rfl
  intro v hv
  rw [← card_neighborFinset_eq_degree, degreeOn]
  congr 1
  ext w
  simp only [B, mem_neighborFinset, between_adj, mem_coe, mem_filter, hv, true_and]
  have hv' : v ∉ a := fun ha ↦ disjoint_left.mp h ha hv
  simp [hv', and_comm]

/-- A maximum cut retains at least half the edges. -/
theorem exists_max_cut (G : SimpleGraph V) : ∃ a : Finset V,
    G.edgeFinset.card ≤ 2 * (G.between (a : Set V) (↑(aᶜ) : Set V)).edgeFinset.card ∧
    ∀ b : Finset V, (G.between (b : Set V) (↑(bᶜ) : Set V)).edgeFinset.card ≤
      (G.between (a : Set V) (↑(aᶜ) : Set V)).edgeFinset.card := by
  obtain ⟨a, b, hd, hab, he⟩ := exists_cut_on G univ
  have hb : b = aᶜ := by
    ext v
    rw [mem_compl]
    refine ⟨fun hv ha ↦ disjoint_left.mp hd ha hv, fun hv ↦ ?_⟩
    have h : v ∈ a ∪ b := hab ▸ mem_univ v
    exact (mem_union.mp h).resolve_left hv
  rw [edgesOn_univ, ← card_edges_between G hd, hb] at he
  obtain ⟨c, _, hc⟩ := exists_max_image (univ : Finset (Finset V))
    (fun c ↦ (G.between (c : Set V) (↑(cᶜ) : Set V)).edgeFinset.card) univ_nonempty
  exact ⟨c, he.trans (Nat.mul_le_mul_left _ (hc a (mem_univ _))), fun b ↦ hc b (mem_univ _)⟩

/-- The minimum-degree pruning algorithm loses at most `d` edges per removed
vertex. The threshold is allowed to be real, so no rounding is required. -/
theorem exists_min_degree_prune (G : SimpleGraph V) (s : Finset V) (d : ℝ) :
    ∃ t ⊆ s, (edgesOn G s : ℝ) ≤ (edgesOn G t : ℝ) + ((s.card : ℝ) - t.card) * d ∧
      ∀ v ∈ t, d ≤ (degreeOn G t v : ℝ) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ v ∈ s, d ≤ (degreeOn G s v : ℝ)
    · exact ⟨s, Subset.rfl, by simp, h⟩
    push Not at h
    obtain ⟨v, hv, hd⟩ := h
    obtain ⟨t, ht, he, hdeg⟩ := ih (s.erase v) (erase_ssubset hv)
    have hsplit : edgesOn G s = edgesOn G (s.erase v) + degreeOn G s v := by
      have hh := edgesOn_insert G (notMem_erase v s)
      rwa [insert_erase hv, ← degreeOn_insert_self G (s.erase v) v, insert_erase hv] at hh
    have hsplit' : (edgesOn G s : ℝ) = (edgesOn G (s.erase v) : ℝ) + degreeOn G s v := by
      exact_mod_cast hsplit
    have hcard : ((s.erase v).card : ℝ) + 1 = s.card := by
      exact_mod_cast card_erase_add_one hv
    have hcount : (((s.erase v).card : ℝ) - t.card) * d + d = ((s.card : ℝ) - t.card) * d := by
      rw [← hcard]
      ring
    exact ⟨t, ht.trans (erase_subset _ _), by linarith, hdeg⟩

/-- Adjoining an `|a|`-subset of the complement retains at least the
`|a| / |t|` fraction of edges of `a ∪ t` which touch `a`. -/
theorem exists_keep_touching_fraction (G : SimpleGraph V) {a t : Finset V}
    (hdis : Disjoint a t) (ha : a.card ≤ t.card) :
    ∃ b ⊆ t, b.card = a.card ∧
      a.card * (edgesOn G (a ∪ t) - edgesOn G t) ≤ t.card * edgesOn G (a ∪ b) := by
  obtain ⟨b, hbt, hb, hweight⟩ := exists_subset_card_sum_ge t (degreeOn G a) ha
  have hfull := edgesOn_union G hdis
  have hpartial := edgesOn_union G (hdis.mono_right hbt)
  have htouch : edgesOn G (a ∪ t) - edgesOn G t = edgesOn G a + ∑ v ∈ t, degreeOn G a v := by
    omega
  refine ⟨b, hbt, hb, ?_⟩
  calc
    _ = a.card * edgesOn G a + a.card * ∑ v ∈ t, degreeOn G a v := by rw [htouch, mul_add]
    _ ≤ t.card * edgesOn G a + t.card * ∑ v ∈ b, degreeOn G a v :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ha) hweight
    _ = t.card * (edgesOn G a + ∑ v ∈ b, degreeOn G a v) := by rw [mul_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- The power-normalized edge count of the graph induced on `s`. -/
noncomputable def inducedDensity (G : SimpleGraph V) (x : ℝ) (s : Finset V) : ℝ :=
  (edgesOn G s : ℝ) / (s.card : ℝ) ^ (1 + x)

/-- Maximize the normalized edge count over all induced subgraphs. -/
theorem exists_inducedDensity_max (G : SimpleGraph V) (x : ℝ) :
    ∃ s : Finset V, ∀ t : Finset V, inducedDensity G x t ≤ inducedDensity G x s := by
  obtain ⟨s, _, h⟩ := exists_max_image (univ : Finset (Finset V)) (inducedDensity G x)
    univ_nonempty
  exact ⟨s, fun t ↦ h t (mem_univ _)⟩

private theorem nonempty_of_edgesOn_pos (G : SimpleGraph V) {s : Finset V}
    (h : 0 < edgesOn G s) : s.Nonempty := by
  by_contra hs
  simp [not_nonempty_iff_eq_empty.mp hs] at h

private theorem edgesOn_le_mul_rpow_of_density_le (G : SimpleGraph V) {x : ℝ} {s t : Finset V}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : inducedDensity G x t ≤ inducedDensity G x s) :
    (edgesOn G t : ℝ) ≤ (edgesOn G s : ℝ) * ((t.card : ℝ) / s.card) ^ (1 + x) := by
  have hsp : 0 < (s.card : ℝ) ^ (1 + x) := Real.rpow_pos_of_pos (by exact_mod_cast hs.card_pos) _
  have htp : 0 < (t.card : ℝ) ^ (1 + x) := Real.rpow_pos_of_pos (by exact_mod_cast ht.card_pos) _
  rw [inducedDensity, inducedDensity, div_le_div_iff₀ htp hsp] at h
  rw [Real.div_rpow (by positivity) (by positivity), ← mul_div_assoc, le_div_iff₀ hsp]
  exact h

/-- In a density maximizer, deleting the vertices with degree above `K e/|s|`
leaves more than half the edges. The explicit numerical condition on `K`
is independent of the order and density of the original graph. -/
theorem half_edges_after_remove_high_degrees (G : SimpleGraph V) {x K : ℝ}
    (hx : 0 < x) (hK : 4 ≤ K) (hKpow : 4 * (4 / K) ^ x < 1)
    {s : Finset V} (hEs : 0 < edgesOn G s)
    (hmax : ∀ t ⊆ s, inducedDensity G x t ≤ inducedDensity G x s) :
    (edgesOn G s : ℝ) / 2 < edgesOn G
      (s.filter (fun v ↦ (degreeOn G s v : ℝ) ≤ K * ((edgesOn G s : ℝ) / s.card))) := by
  let e : ℝ := edgesOn G s
  let n : ℝ := s.card
  let D : ℝ := e / n
  let a : Finset V := s.filter (fun v ↦ K * D < (degreeOn G s v : ℝ))
  let t : Finset V := s \ a
  have hs := nonempty_of_edgesOn_pos G hEs
  have he : 0 < e := Nat.cast_pos.mpr hEs
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hD : 0 < D := div_pos he hn
  have hnD : n * D = e := by dsimp [D]; field_simp
  have hKpos : 0 < K := by linarith
  have has : a ⊆ s := filter_subset _ _
  have hts : t ⊆ s := sdiff_subset
  have hdis : Disjoint a t := disjoint_sdiff_self_right
  have hat : a ∪ t = s := union_sdiff_of_subset has
  have hcards : (a.card : ℝ) + (t.card : ℝ) = n := by
    change _ = (s.card : ℝ)
    exact_mod_cast ((card_union_of_disjoint hdis).symm.trans (congrArg Finset.card hat))
  have hsize : (a.card : ℝ) ≤ 2 * n / K := by
    have hdeg : (a.card : ℝ) * (K * D) ≤ 2 * e := calc
      _ = ∑ v ∈ a, K * D := by simp
      _ ≤ ∑ v ∈ a, (degreeOn G s v : ℝ) :=
        sum_le_sum (fun _ hv ↦ (mem_filter.mp hv).2.le)
      _ ≤ ∑ v ∈ s, (degreeOn G s v : ℝ) := sum_le_sum_of_subset_of_nonneg has
        (fun _ _ _ ↦ Nat.cast_nonneg _)
      _ = 2 * e := by
        change _ = 2 * (edgesOn G s : ℝ)
        exact_mod_cast sum_degreeOn_eq_twice_edgesOn G s
    apply (le_div_iff₀ hKpos).2
    apply le_of_mul_le_mul_right _ hD
    calc
      _ = (a.card : ℝ) * (K * D) := by ring
      _ ≤ 2 * e := hdeg
      _ = _ := by rw [mul_assoc, hnD]
  have hle : a.card ≤ t.card := by
    have h1 := (le_div_iff₀ hKpos).mp hsize
    have h2 := mul_le_mul_of_nonneg_left hK (show 0 ≤ (a.card : ℝ) from by positivity)
    exact_mod_cast (show (a.card : ℝ) ≤ t.card by linarith)
  have ht_eq : t = s.filter (fun v ↦ (degreeOn G s v : ℝ) ≤ K * D) := by
    ext v
    by_cases h : v ∈ s <;> simp [t, a, h]
  change e / 2 < edgesOn G (s.filter (fun v ↦ (degreeOn G s v : ℝ) ≤ K * D))
  rw [← ht_eq]
  by_contra! hhalf
  have ha : a.Nonempty := by
    by_contra h
    have hae := not_nonempty_iff_eq_empty.mp h
    have hte : t = s := by simp [t, hae]
    rw [hte] at hhalf
    change e ≤ e / 2 at hhalf
    linarith
  obtain ⟨b, hbt, hb, hretain⟩ := exists_keep_touching_fraction G hdis hle
  let u := a ∪ b
  have hu : u.Nonempty := ha.mono subset_union_left
  have hus : u ⊆ s := union_subset has (hbt.trans hts)
  have hucard : (u.card : ℝ) = 2 * a.card := by
    have hcardNat : u.card = 2 * a.card := by
      dsimp [u]
      rw [card_union_of_disjoint (hdis.mono_right hbt), hb, two_mul]
    exact_mod_cast hcardNat
  have hretain' : (a.card : ℝ) * (e - edgesOn G t) ≤ t.card * (edgesOn G u : ℝ) := by
    rw [hat] at hretain
    have hmono := edgesOn_mono G hts
    have hh : (a.card : ℝ) * (↑(edgesOn G s - edgesOn G t) : ℝ) ≤
        t.card * (edgesOn G u : ℝ) := by exact_mod_cast hretain
    rwa [Nat.cast_sub hmono] at hh
  have hlo : (a.card : ℝ) * (e / 2) ≤ n * (edgesOn G u : ℝ) := calc
    _ ≤ (a.card : ℝ) * (e - edgesOn G t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ t.card * (edgesOn G u : ℝ) := hretain'
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ a.card by positivity])
      (by positivity)
  let r : ℝ := 2 * a.card / n
  have hr : 0 < r := div_pos (by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) ha.card_pos) hn
  have hrK : r ≤ 4 / K := (div_le_iff₀ hn).2 (calc
    2 * (a.card : ℝ) ≤ 2 * (2 * n / K) := mul_le_mul_of_nonneg_left hsize (by norm_num)
    _ = 4 / K * n := by ring)
  have hsmall : 4 * r ^ x < 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hrK hx.le) (by norm_num)).trans_lt hKpow
  have hlower : e * (r / 4) ≤ (edgesOn G u : ℝ) := calc
    _ = (a.card : ℝ) * (e / 2) / n := by dsimp [r]; ring
    _ ≤ _ := (div_le_iff₀ hn).2 (by simpa only [mul_comm] using hlo)
  have hupper : (edgesOn G u : ℝ) ≤ e * r * r ^ x := calc
    _ ≤ (edgesOn G s : ℝ) * ((u.card : ℝ) / s.card) ^ (1 + x) :=
      edgesOn_le_mul_rpow_of_density_le G hs hu (hmax u hus)
    _ = _ := by
      change e * ((u.card : ℝ) / n) ^ (1 + x) = _
      rw [hucard, ← show r = 2 * (a.card : ℝ) / n from rfl, Real.rpow_add hr, Real.rpow_one, mul_assoc]
  have hstrict : e * r * r ^ x < e * (r / 4) := calc
    _ < e * r * (1 / 4) := mul_lt_mul_of_pos_left (by linarith) (mul_pos he hr)
    _ = _ := by ring
  exact (not_lt_of_ge (hlower.trans hupper)) hstrict

/-- After both deletions, a density maximizer still has more than a quarter
of its original edges, with degrees in the claimed window. -/
theorem exists_pruned_of_density_maximizer (G : SimpleGraph V) {x K : ℝ}
    (hx : 0 < x) (hK : 4 ≤ K) (hKpow : 4 * (4 / K) ^ x < 1)
    {s : Finset V} (hEs : 0 < edgesOn G s)
    (hmax : ∀ t ⊆ s, inducedDensity G x t ≤ inducedDensity G x s) :
    ∃ t ⊆ s, (edgesOn G s : ℝ) / 4 < edgesOn G t ∧
      ∀ v ∈ t, ((edgesOn G s : ℝ) / s.card) / 4 ≤ (degreeOn G t v : ℝ) ∧
        (degreeOn G t v : ℝ) ≤ K * ((edgesOn G s : ℝ) / s.card) := by
  have hs := nonempty_of_edgesOn_pos G hEs
  let D : ℝ := (edgesOn G s : ℝ) / s.card
  have hD : 0 < D := div_pos (by exact_mod_cast hEs) (by exact_mod_cast hs.card_pos)
  have hEq : (s.card : ℝ) * D = edgesOn G s := by dsimp [D]; field_simp
  let l := s.filter (fun v ↦ (degreeOn G s v : ℝ) ≤ K * D)
  have hhalf : (edgesOn G s : ℝ) / 2 < edgesOn G l :=
    half_edges_after_remove_high_degrees G hx hK hKpow hEs hmax
  obtain ⟨t, htl, hprune, hdeg⟩ := exists_min_degree_prune G l (D / 4)
  have hls : l ⊆ s := filter_subset _ _
  have hts := htl.trans hls
  have hcost : ((l.card : ℝ) - t.card) * (D / 4) ≤ (edgesOn G s : ℝ) / 4 := calc
    _ ≤ (s.card : ℝ) * (D / 4) :=
      mul_le_mul_of_nonneg_right (by
        have hl : (l.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hls
        linarith [show (0 : ℝ) ≤ t.card by positivity]) (by positivity)
    _ = _ := by linarith
  have hquarter : (edgesOn G s : ℝ) / 4 < edgesOn G t := by linarith
  exact ⟨t, hts, hquarter, fun v hv ↦ ⟨hdeg v hv,
    (Nat.cast_le.mpr (degreeOn_mono G hts v)).trans (mem_filter.mp (htl hv)).2⟩⟩

/-- Regularization inside an arbitrary graph. Here `D = e(S)/|S|` for an
induced density maximizer `S`, and the output is induced on a subset `t` of
`S`. Its normalized edge count loses only a factor of four. -/
theorem exists_regularized_induced (G : SimpleGraph V) {x K : ℝ}
    (hx : 0 < x) (hK : 4 ≤ K) (hKpow : 4 * (4 / K) ^ x < 1)
    (hE : 0 < G.edgeFinset.card) :
    ∃ t : Finset V, t.Nonempty ∧ ∃ D : ℝ, 0 < D ∧
      inducedDensity G x univ * (t.card : ℝ) ^ x ≤ D ∧
      inducedDensity G x univ / 4 ≤ inducedDensity G x t ∧
      ∀ v ∈ t, D / 4 ≤ (degreeOn G t v : ℝ) ∧ (degreeOn G t v : ℝ) ≤ K * D := by
  obtain ⟨s, hmax⟩ := exists_inducedDensity_max G x
  have hEu : 0 < edgesOn G univ := by simpa using hE
  have hNu := (nonempty_of_edgesOn_pos G hEu).card_pos
  have hpos : 0 < inducedDensity G x univ := div_pos (by exact_mod_cast hEu)
    (Real.rpow_pos_of_pos (by exact_mod_cast hNu) _)
  have hEs : 0 < edgesOn G s := by
    have hh := hpos.trans_le (hmax univ)
    by_contra! h
    exact (div_nonpos_of_nonpos_of_nonneg (Nat.cast_nonpos.mpr (Nat.eq_zero_of_le_zero h))
      (Real.rpow_nonneg (by positivity) _)).not_gt hh
  have hs := nonempty_of_edgesOn_pos G hEs
  let D : ℝ := (edgesOn G s : ℝ) / s.card
  have hD : 0 < D := div_pos (by exact_mod_cast hEs) (by exact_mod_cast hs.card_pos)
  obtain ⟨t, hts, hquarter, hdeg⟩ :=
    exists_pruned_of_density_maximizer G hx hK hKpow hEs (fun u _ ↦ hmax u)
  have hEt : 0 < edgesOn G t := Nat.cast_pos.mp
    ((show 0 ≤ (edgesOn G s : ℝ) / 4 by positivity).trans_lt hquarter)
  have ht := nonempty_of_edgesOn_pos G hEt
  have hcard : (t.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hts
  have hnorm : inducedDensity G x s / 4 ≤ inducedDensity G x t := calc
    _ = (edgesOn G s : ℝ) / 4 / (s.card : ℝ) ^ (1 + x) := by rw [inducedDensity, div_right_comm]
    _ ≤ (edgesOn G t : ℝ) / (s.card : ℝ) ^ (1 + x) :=
      div_le_div_of_nonneg_right hquarter.le (Real.rpow_nonneg (by positivity) _)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos (by exact_mod_cast ht.card_pos) _)
      (Real.rpow_le_rpow (by positivity) hcard (by linarith))
  have hDs : inducedDensity G x s * (s.card : ℝ) ^ x = D := by
    have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
    rw [inducedDensity, Real.rpow_add hn, Real.rpow_one]
    dsimp [D]
    field_simp [(Real.rpow_pos_of_pos hn x).ne']
  refine ⟨t, ht, D, hD, ?_, (div_le_div_of_nonneg_right (hmax univ) (by norm_num)).trans hnorm, hdeg⟩
  calc
    _ ≤ inducedDensity G x s * (t.card : ℝ) ^ x :=
      mul_le_mul_of_nonneg_right (hmax univ) (Real.rpow_nonneg (by positivity) _)
    _ ≤ inducedDensity G x s * (s.card : ℝ) ^ x :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hcard hx.le)
        (hpos.trans_le (hmax univ)).le
    _ = _ := hDs

/-- A choice of the high-degree cutoff constant for any positive power increment. -/
noncomputable def regularizationK (x : ℝ) : ℝ := 4 * (8 : ℝ) ^ x⁻¹

theorem four_le_regularizationK {x : ℝ} (hx : 0 < x) : 4 ≤ regularizationK x := by
  have h : 1 ≤ (8 : ℝ) ^ x⁻¹ := by
    simpa using Real.rpow_le_rpow zero_le_one (by norm_num : (1 : ℝ) ≤ 8) (inv_nonneg.mpr hx.le)
  unfold regularizationK
  linarith

theorem regularizationK_pow {x : ℝ} (hx : 0 < x) : 4 * (4 / regularizationK x) ^ x < 1 := by
  have h : (4 : ℝ) / regularizationK x = 1 / (8 : ℝ) ^ x⁻¹ := by
    unfold regularizationK
    field_simp
  rw [h, Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,
    Real.rpow_inv_rpow (by norm_num) hx.ne']
  norm_num

/-- Edge count divided by `|V|^(1+x)`, independent of decidability instances. -/
noncomputable def normalizedEdgeCount (G : SimpleGraph V) (x : ℝ) : ℝ :=
  (Nat.card G.edgeSet : ℝ) / (Nat.card V : ℝ) ^ (1 + x)

theorem card_edges_eq_nat_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card = Nat.card G.edgeSet := by rw [Nat.card_eq_fintype_card, card_edgeSet]

theorem normalizedEdgeCount_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    normalizedEdgeCount G x = (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ^ (1 + x) := by
  rw [normalizedEdgeCount, ← card_edges_eq_nat_card, Nat.card_eq_fintype_card]

theorem normalizedEdgeCount_induce (G : SimpleGraph V) (x : ℝ) (s : Finset V) :
    normalizedEdgeCount (G.induce (s : Set V)) x = inducedDensity G x s := by
  rw [normalizedEdgeCount_eq, ← edgesOn_eq_card_induce, inducedDensity]
  simp

theorem normalizedEdgeCount_eq_inducedDensity_univ (G : SimpleGraph V) (x : ℝ) :
    normalizedEdgeCount G x = inducedDensity G x univ := by
  simp [normalizedEdgeCount_eq, inducedDensity]

/-- A spanning bipartite subgraph retaining at least half the edges. -/
theorem exists_bipartite_subgraph_half_edges (G : SimpleGraph V) :
    ∃ B : SimpleGraph V, B ≤ G ∧ B.IsBipartite ∧ Nat.card G.edgeSet ≤ 2 * Nat.card B.edgeSet := by
  obtain ⟨a, hcut, _⟩ := exists_max_cut G
  exact ⟨G.between (a : Set V) (↑(aᶜ) : Set V), between_le,
    between_isBipartite (Finset.disjoint_coe.mpr (disjoint_compl_right : Disjoint a aᶜ)),
    by simpa only [card_edges_eq_nat_card] using hcut⟩

/-- Bipartite regularization with a prescribed admissible high-degree cutoff
constant. The construction first takes a maximum cut and then induces `J`
on the surviving vertices. The output is `H`-free whenever `G` is. Its normalized
density loses only a factor of eight, and its degrees are between `D/4` and `K*D`. -/
theorem exists_bipartite_regularization_with {W : Type*} {H : SimpleGraph W} (G : SimpleGraph V)
    (hfree : H.Free G) {x K : ℝ} (hx : 0 < x) (hK : 4 ≤ K)
    (hKpow : 4 * (4 / K) ^ x < 1) (hE : 0 < Nat.card G.edgeSet) :
    ∃ (s : Finset V) (J : SimpleGraph (s : Set V)) (D : ℝ), s.Nonempty ∧ 0 < D ∧
      J.IsBipartite ∧ J ⊑ G ∧ H.Free J ∧
      normalizedEdgeCount G x * (s.card : ℝ) ^ x / 2 ≤ D ∧
      normalizedEdgeCount G x / 8 ≤ normalizedEdgeCount J x ∧
      ∀ v, D / 4 ≤ (J.degree v : ℝ) ∧ (J.degree v : ℝ) ≤ K * D := by
  obtain ⟨B, hBG, hb, hcut⟩ := exists_bipartite_subgraph_half_edges G
  have hEB : 0 < B.edgeFinset.card := by rw [card_edges_eq_nat_card]; omega
  obtain ⟨s, hs, D, hD, hDlow, hdensity, hdeg⟩ := exists_regularized_induced B hx hK hKpow hEB
  let J := B.induce (s : Set V)
  have hJ : J ⊑ G := ⟨(Copy.ofLE B G hBG).comp (Copy.induce B _)⟩
  have hJbip : J.IsBipartite := ⟨Hom.comp hb.some (Copy.induce B _).toHom⟩
  have hcut' : normalizedEdgeCount G x / 2 ≤ normalizedEdgeCount B x := by
    rw [normalizedEdgeCount, normalizedEdgeCount, div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact_mod_cast hcut
  rw [← normalizedEdgeCount_eq_inducedDensity_univ] at hDlow hdensity
  rw [← normalizedEdgeCount_induce] at hdensity
  refine ⟨s, J, D, hs, hD, hJbip, hJ, fun h ↦ hfree (h.trans hJ), ?_, ?_, ?_⟩
  · rw [← div_mul_eq_mul_div]
    exact (mul_le_mul_of_nonneg_right hcut' (by positivity)).trans hDlow
  · exact (by linarith : normalizedEdgeCount G x / 8 ≤ normalizedEdgeCount B x / 4).trans hdensity
  · intro v
    have h' := hdeg v v.property
    rw [degreeOn_eq_degree_induce B s v] at h'
    dsimp only [J]
    simpa only [degree_eq_nat_card] using h'

/-- A bound for bipartite, almost-regular `H`-free graphs transfers to an
extremal bound for all hosts, with an eightfold loss in the constant. -/
theorem extremalNumber_le_of_bipartite_almost_regular {W : Type*} (H : SimpleGraph W)
    {x K C : ℝ} (hx : 0 < x) (hK : 4 ≤ K) (hKpow : 4 * (4 / K) ^ x < 1) (hC : 0 ≤ C)
    (h : ∀ {U : Type} [Fintype U] [Nonempty U] (F : SimpleGraph U), F.IsBipartite → H.Free F →
      (∃ d : ℝ, 0 < d ∧ ∀ v, d ≤ (F.degree v : ℝ) ∧ (F.degree v : ℝ) ≤ (4 * K) * d) →
      normalizedEdgeCount F x ≤ C) (n : ℕ) :
    (extremalNumber n H : ℝ) ≤ (8 * C) * (n : ℝ) ^ (1 + x) := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg H (by positivity)]
  intro G _ hfree
  by_cases hE : 0 < Nat.card G.edgeSet
  · obtain ⟨s, J, D, hs, hD, hbip, _, hJ, _, hcount, hdeg⟩ :=
      exists_bipartite_regularization_with G hfree hx hK hKpow hE
    let : Nonempty (s : Set (Fin n)) := Finset.coe_nonempty.mpr hs |>.to_subtype
    have hC' := h J hbip hJ ⟨D / 4, by positivity, fun v ↦ ⟨(hdeg v).1,
      (hdeg v).2.trans_eq (by ring)⟩⟩
    have hratio : normalizedEdgeCount G x ≤ 8 * C := by linarith
    have hGpos : 0 < G.edgeFinset.card := by rwa [card_edges_eq_nat_card]
    have hn := (nonempty_of_edgesOn_pos G (by simpa using hGpos : 0 < edgesOn G univ)).card_pos
    have hp : 0 < (Fintype.card (Fin n) : ℝ) ^ (1 + x) :=
      Real.rpow_pos_of_pos (by simpa using (Nat.cast_pos.mpr hn : 0 < ((univ : Finset (Fin n)).card : ℝ))) _
    exact (div_le_iff₀ hp).mp (by simpa [normalizedEdgeCount_eq] using hratio)
  · have hzero : G.edgeFinset.card = 0 := by rw [card_edges_eq_nat_card]; omega
    rw [hzero, Nat.cast_zero]
    positivity

end Erdos571Regularization
