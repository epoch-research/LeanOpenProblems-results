import Submission.Basic

/-!
# Potential Function and Strong Induction Reduction for Erdős Problem 184

Defines:
- `log2 x := Real.log x / Real.log 2`
- `potF d := if d = 0 then 0 else 1 - 1 / log2 (d + 2)`
- `graphPhi G := ∑ v, potF (G.degree v)`
- `vertWeight d := 600 / (d * (log2 (d + 2))^2)`

Proves:
- Analytic properties of `potF`: monotonicity, `0 ≤ potF d < 1`, `potF 1 > 1/3`, `potF 2 = 1/2`,
  and the key difference lower bound `potF d - potF (d - 2) ≥ 1 / (d * (log2 (d + 2))^2)` for `d ≥ 2`.
- Strong induction reduction (`hasCycleEdgeDecomp_of_potential_step`): if every nonempty graph `G`
  admits a nonempty cycle-edge packing `D` with `|D| ≤ K * (Φ(G) - Φ(G \ D))`, then every graph `G`
  on `n` vertices decomposes into at most `K * n` cycles and edges.
- Easy cases of the step lemma:
  - Case 1 (`potential_step_deg_one`): existence of a degree-1 vertex (`|D| = 1 ≤ 3 * ΔΦ`).
  - Case 2 (`potential_step_heavy_cycle`): existence of a simple cycle of weight `≥ 1`
    (`|D| = 1 ≤ 600 * ΔΦ`).
  - Case 3 (`potential_step_small_set`): removing all edges incident to a small set `S'`
    (`|S'| > m / 6`, `|U| ≤ m₀`, `∀ v ∈ S', 2 ≤ deg v`) gives `|D| ≤ 12 * m₀ * ΔΦ`.
-/

open SimpleGraph Finset

namespace Erdos184

section PotentialFunction

/-- Base-2 logarithm. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

lemma log2_pos {x : ℝ} (hx : 1 < x) : 0 < log2 x :=
  div_pos (Real.log_pos hx) (Real.log_pos (by norm_num))

lemma log2_two : log2 2 = 1 := by
  unfold log2
  exact div_self (ne_of_gt (Real.log_pos (by norm_num)))

lemma log2_four : log2 4 = 2 := by
  unfold log2
  have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  have hpos : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  push_cast
  field_simp

lemma log2_three_gt : (3 : ℝ) / 2 < log2 3 := by
  unfold log2
  have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) h2pos]
  have h98 : Real.log 8 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    have : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    have : (9 : ℝ) = 3 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  linarith

lemma log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) (Real.log_pos (by norm_num))

lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (le_of_lt (Real.log_pos (by norm_num)))

lemma log2_ge_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ log2 x := by
  rw [← log2_two]
  exact log2_le_log2 (by norm_num) hx

lemma log_two_lt_one : Real.log 2 < 1 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have := Real.log_lt_log (by norm_num) hexp
  rwa [Real.log_exp] at this

/-- Vertex potential function: `f(0) = 0`, `f(d) = 1 - 1 / log₂(d + 2)` for `d ≥ 1`. -/
noncomputable def potF (d : ℕ) : ℝ :=
  if d = 0 then 0 else 1 - 1 / log2 ((d : ℝ) + 2)

open Classical in
/-- Graph potential `Φ(G) = ∑ v, potF (G.degree v)`. -/
noncomputable def graphPhi {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ v : V, potF (G.degree v)

/-- Vertex weight `w(d) = 600 / (d * log₂(d + 2)^2)`. -/
noncomputable def vertWeight (d : ℕ) : ℝ :=
  600 / ((d : ℝ) * (log2 ((d : ℝ) + 2)) ^ 2)

@[simp] lemma potF_zero : potF 0 = 0 := by simp [potF]

lemma potF_of_pos {d : ℕ} (hd : 0 < d) : potF d = 1 - 1 / log2 ((d : ℝ) + 2) := by
  simp [potF, Nat.ne_of_gt hd]

lemma potF_nonneg (d : ℕ) : 0 ≤ potF d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [potF_of_pos hd]
    have hge : 1 ≤ log2 ((d : ℝ) + 2) := log2_ge_one (by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith)
    have hle : 1 / log2 ((d : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hge
    linarith

lemma potF_lt_one (d : ℕ) : potF d < 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [potF_of_pos hd]
    have hpos : 0 < log2 ((d : ℝ) + 2) := log2_pos (by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith)
    have : 0 < 1 / log2 ((d : ℝ) + 2) := div_pos one_pos hpos
    linarith

lemma potF_one_gt : (1 : ℝ) / 3 < potF 1 := by
  rw [potF_of_pos (by norm_num)]
  have h3 : (1 : ℝ) + 2 = 3 := by norm_num
  rw [Nat.cast_one, h3]
  have hlt := log2_three_gt
  have hpos : 0 < log2 3 := by linarith
  have hinv : 1 / log2 3 < 2 / 3 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith
  linarith

lemma potF_two : potF 2 = 1 / 2 := by
  rw [potF_of_pos (by norm_num)]
  have h4 : ((2 : ℕ) : ℝ) + 2 = 4 := by norm_num
  rw [h4, log2_four]
  norm_num

lemma potF_mono {a b : ℕ} (h : a ≤ b) : potF a ≤ potF b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [potF_zero]; exact potF_nonneg b
  · have hb : 0 < b := lt_of_lt_of_le ha h
    rw [potF_of_pos ha, potF_of_pos hb]
    have ha_pos : 0 < log2 ((a : ℝ) + 2) := log2_pos (by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      linarith)
    have hle : log2 ((a : ℝ) + 2) ≤ log2 ((b : ℝ) + 2) :=
      log2_le_log2 (by positivity) (by
        have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
        linarith)
    have hdiv : 1 / log2 ((b : ℝ) + 2) ≤ 1 / log2 ((a : ℝ) + 2) :=
      one_div_le_one_div_of_le ha_pos hle
    linarith

lemma potF_ge_half {d : ℕ} (hd : 2 ≤ d) : (1 : ℝ) / 2 ≤ potF d := by
  rw [← potF_two]
  exact potF_mono hd

/-- Key analytic lower bound: for `d ≥ 2`, `potF d - potF (d - 2) ≥ 1 / (d * log₂(d + 2)^2)`. -/
lemma potF_diff_two {d : ℕ} (hd : 2 ≤ d) :
    1 / ((d : ℝ) * (log2 ((d : ℝ) + 2)) ^ 2) ≤ potF d - potF (d - 2) := by
  rcases eq_or_lt_of_le hd with rfl | hgt
  · rw [potF_two, show 2 - 2 = 0 from rfl, potF_zero]
    have h4 : ((2 : ℕ) : ℝ) + 2 = 4 := by norm_num
    rw [h4, log2_four]
    norm_num
  · have hd3 : 3 ≤ d := hgt
    have hd_pos : 0 < d := by omega
    have hdm2_pos : 0 < d - 2 := by omega
    rw [potF_of_pos hd_pos, potF_of_pos hdm2_pos]
    have hcast : ((d - 2 : ℕ) : ℝ) + 2 = (d : ℝ) := by
      have : (2 : ℕ) ≤ d := hd
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hcast]
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hlog_d_pos : 0 < log2 (d : ℝ) := log2_pos (by linarith)
    have hlog_d2_pos : 0 < log2 ((d : ℝ) + 2) := log2_pos (by linarith)
    have hlog_le : log2 (d : ℝ) ≤ log2 ((d : ℝ) + 2) :=
      log2_le_log2 (by linarith) (by linarith)
    have hdiff_eq : (1 - 1 / log2 ((d : ℝ) + 2)) - (1 - 1 / log2 (d : ℝ)) =
        (log2 ((d : ℝ) + 2) - log2 (d : ℝ)) / (log2 (d : ℝ) * log2 ((d : ℝ) + 2)) := by
      field_simp
      ring
    rw [hdiff_eq]
    have hnum_ge : 1 / (d : ℝ) ≤ log2 ((d : ℝ) + 2) - log2 (d : ℝ) := by
      unfold log2
      rw [← sub_div]
      have hlog_sub : Real.log ((d : ℝ) + 2) - Real.log (d : ℝ) = Real.log (((d : ℝ) + 2) / (d : ℝ)) := by
        rw [Real.log_div (by linarith) (by linarith)]
      rw [hlog_sub]
      have hlog_lb : 1 - (((d : ℝ) + 2) / (d : ℝ))⁻¹ ≤ Real.log (((d : ℝ) + 2) / (d : ℝ)) :=
        Real.one_sub_inv_le_log_of_pos (by positivity)
      have hsimp : 1 - (((d : ℝ) + 2) / (d : ℝ))⁻¹ = 2 / ((d : ℝ) + 2) := by
        field_simp; ring
      rw [hsimp] at hlog_lb
      have h2_ge : 1 / (d : ℝ) ≤ 2 / ((d : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_lt : Real.log 2 < 1 := log_two_lt_one
      rw [div_le_div_iff₀ (by linarith) hlog2_pos]
      have hmul : 1 ≤ (d : ℝ) * (2 / ((d : ℝ) + 2)) := by
        calc (1 : ℝ) = (d : ℝ) * (1 / (d : ℝ)) := by field_simp
          _ ≤ (d : ℝ) * (2 / ((d : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_left h2_ge (by linarith)
      have hmul2 : (d : ℝ) * (2 / ((d : ℝ) + 2)) ≤ (d : ℝ) * Real.log (((d : ℝ) + 2) / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_lb (by linarith)
      linarith
    have hdenom_le : log2 (d : ℝ) * log2 ((d : ℝ) + 2) ≤ (log2 ((d : ℝ) + 2)) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hlog_le (le_of_lt hlog_d2_pos)
    have hstep1 : (1 / (d : ℝ)) / (log2 ((d : ℝ) + 2)) ^ 2 ≤
        (log2 ((d : ℝ) + 2) - log2 (d : ℝ)) / (log2 (d : ℝ) * log2 ((d : ℝ) + 2)) := by
      calc (1 / (d : ℝ)) / (log2 ((d : ℝ) + 2)) ^ 2
          ≤ (log2 ((d : ℝ) + 2) - log2 (d : ℝ)) / (log2 ((d : ℝ) + 2)) ^ 2 :=
            div_le_div_of_nonneg_right hnum_ge (by positivity)
        _ ≤ (log2 ((d : ℝ) + 2) - log2 (d : ℝ)) / (log2 (d : ℝ) * log2 ((d : ℝ) + 2)) := by
            refine div_le_div_of_nonneg_left ?_ (mul_pos hlog_d_pos hlog_d2_pos) hdenom_le
            linarith [hnum_ge, show (0 : ℝ) < 1 / (d : ℝ) by positivity]
    have hEq : 1 / ((d : ℝ) * (log2 ((d : ℝ) + 2)) ^ 2) =
        (1 / (d : ℝ)) / (log2 ((d : ℝ) + 2)) ^ 2 := by ring
    rwa [hEq]

lemma graphPhi_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) : 0 ≤ graphPhi G := by
  classical
  unfold graphPhi
  exact Finset.sum_nonneg fun v _ => potF_nonneg _

lemma graphPhi_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphPhi G ≤ (Fintype.card V : ℝ) := by
  classical
  unfold graphPhi
  calc ∑ v : V, potF (G.degree v)
      ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ => le_of_lt (potF_lt_one _)
    _ = (Fintype.card V : ℝ) := by simp

lemma graphPhi_mono {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    graphPhi G₁ ≤ graphPhi G₂ := by
  classical
  unfold graphPhi
  refine Finset.sum_le_sum fun v _ => potF_mono ?_
  simp only [SimpleGraph.degree]
  refine Finset.card_le_card fun w hw => ?_
  rw [mem_neighborFinset] at hw ⊢
  exact h hw

end PotentialFunction

section StrongInduction

/-- Strong induction reduction: if there is a constant `K ≥ 0` such that every nonempty graph
on `V` admits a nonempty cycle-edge packing `D` with `|D| ≤ K * (Φ(G) - Φ(G \ D))`, then every
graph `G` on `V` admits a cycle-edge decomposition of size at most `⌊K * Φ(G)⌋₊` (hence `≤ K * |V|`). -/
lemma hasCycleEdgeDecomp_of_potential_step {V : Type*} [Fintype V] (K : ℝ) (hK : 0 ≤ K)
    (hstep : ∀ G : SimpleGraph V, G.edgeSet.Nonempty →
      ∃ D : Finset G.Subgraph, D.Nonempty ∧ IsCycleEdgePacking G D ∧
        (D.card : ℝ) ≤ K * (graphPhi G - graphPhi (removePacking G D))) :
    ∀ G : SimpleGraph V, ∃ k : ℕ, HasCycleEdgeDecomp G k ∧ (k : ℝ) ≤ K * graphPhi G := by
  classical
  intro G
  induction hcard : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hbot : G = ⊥ := by
        ext u v
        simp only [bot_adj, iff_false]
        intro huv
        have hmem : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr huv
        have := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
        omega
      subst hbot
      refine ⟨0, hasCycleEdgeDecomp_bot, ?_⟩
      simp only [Nat.cast_zero]
      exact mul_nonneg hK (graphPhi_nonneg _)
    · have hneE : G.edgeSet.Nonempty := by
        obtain ⟨e, he⟩ := Finset.card_pos.mp (hcard ▸ hm)
        exact ⟨e, mem_edgeFinset.mp he⟩
      obtain ⟨D, hDne, hP, hbound⟩ := hstep G hneE
      have hlt : (removePacking G D).edgeFinset.card < m := by
        rw [← hcard]
        exact edgeFinset_card_removePacking_lt hP hDne
      obtain ⟨k', hdecomp', hk'⟩ := ih _ hlt (removePacking G D) rfl
      refine ⟨D.card + k', hasCycleEdgeDecomp_of_packing hP hdecomp', ?_⟩
      push_cast
      linarith

open Classical in
/-- Case 1 of the potential step: if `G` has a vertex of degree 1, removing its single incident edge
yields a packing of size `1` with `ΔΦ > 1/3`. -/
lemma potential_step_deg_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} (hv : G.degree v = 1) :
    ∃ D : Finset G.Subgraph, D.Nonempty ∧ IsCycleEdgePacking G D ∧
      (D.card : ℝ) ≤ 3 * (graphPhi G - graphPhi (removePacking G D)) := by
  have hne : (G.neighborFinset v).Nonempty := Finset.card_pos.mp (by rw [← SimpleGraph.degree]; omega)
  obtain ⟨w, hw⟩ := hne
  have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hw
  let H := G.subgraphOfAdj hvw
  let D : Finset G.Subgraph := {H}
  have hP : IsCycleEdgePacking G D := by
    refine ⟨?_, ?_⟩
    · intro H' hH'
      rw [Finset.mem_singleton] at hH'
      subst hH'
      exact subgraphOfAdj_isCycleOrEdge G hvw
    · simp [D]
  refine ⟨D, Finset.singleton_nonempty H, hP, ?_⟩
  have hdeg_rem_v : (removePacking G D).degree v = 0 := by
    have hsum := degree_removePacking_add hP.2 v
    rw [Finset.sum_singleton] at hsum
    have hHv : H.spanningCoe.degree v ≥ 1 := by
      rw [SimpleGraph.degree]
      exact Finset.card_pos.mpr ⟨w, by
        rw [mem_neighborFinset, Subgraph.spanningCoe_adj]
        exact rfl⟩
    omega
  have hdeg_le : ∀ x : V, (removePacking G D).degree x ≤ G.degree x := by
    intro x
    have hsum := degree_removePacking_add hP.2 x
    omega
  have hdiff_ge : potF 1 - potF 0 ≤ graphPhi G - graphPhi (removePacking G D) := by
    unfold graphPhi
    rw [← Finset.sum_sub_distrib]
    calc potF 1 - potF 0
        = potF (G.degree v) - potF ((removePacking G D).degree v) := by rw [hv, hdeg_rem_v]
      _ ≤ ∑ x : V, (potF (G.degree x) - potF ((removePacking G D).degree x)) :=
          Finset.single_le_sum (fun x _ => sub_nonneg.mpr (potF_mono (hdeg_le x)))
            (Finset.mem_univ v)
  have hDcard : (D.card : ℝ) = 1 := by simp [D]
  have hpot1 := potF_one_gt
  rw [hDcard]
  rw [potF_zero, sub_zero] at hdiff_ge
  linarith

open Classical in
/-- Case 2 of the potential step: if `G` has a simple cycle `l`
with `∑ v ∈ l.toFinset, vertWeight (G.degree v) ≥ 1`, removing that cycle yields a packing of size 1
with `ΔΦ ≥ 1 / 600`. -/
lemma potential_step_heavy_cycle {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {l : List V} (hl : l ≠ []) (hc : l.IsChain G.Adj) (hn : l.Nodup)
    (hlen : 3 ≤ l.length) (hclose : G.Adj (l.getLast hl) (l.head hl))
    (hheavy : (1 : ℝ) ≤ ∑ v ∈ l.toFinset, vertWeight (G.degree v)) :
    ∃ D : Finset G.Subgraph, D.Nonempty ∧ IsCycleEdgePacking G D ∧
      (D.card : ℝ) ≤ 600 * (graphPhi G - graphPhi (removePacking G D)) := by
  let H := cycleSubgraphOfList G l hl hc hclose
  let D : Finset G.Subgraph := {H}
  have hP : IsCycleEdgePacking G D := by
    refine ⟨?_, ?_⟩
    · intro H' hH'
      rw [Finset.mem_singleton] at hH'
      subst hH'
      exact cycleSubgraphOfList_isCycleOrEdge G hl hc hn hlen hclose
    · simp [D]
  refine ⟨D, Finset.singleton_nonempty H, hP, ?_⟩
  have hHdeg : ∀ v : V, H.spanningCoe.degree v = if v ∈ l then 2 else 0 := by
    intro v
    have h := cycleSubgraphOfList_spanningCoe_degree G hl hc hn hlen hclose v
    convert h
  have hdeg_rem : ∀ v : V, (removePacking G D).degree v =
      if v ∈ l then G.degree v - 2 else G.degree v := by
    intro v
    have hsum := degree_removePacking_add hP.2 v
    rw [Finset.sum_singleton, hHdeg v] at hsum
    split_ifs at hsum ⊢ <;> omega
  have hdeg_ge2 : ∀ v ∈ l.toFinset, 2 ≤ G.degree v := by
    intro v hv
    have hv' : v ∈ l := List.mem_toFinset.mp hv
    have hsum := degree_removePacking_add hP.2 v
    rw [Finset.sum_singleton, hHdeg v, if_pos hv'] at hsum
    omega
  have hdiff_ge : ∑ v ∈ l.toFinset, (potF (G.degree v) - potF (G.degree v - 2)) ≤
      graphPhi G - graphPhi (removePacking G D) := by
    unfold graphPhi
    rw [← Finset.sum_sub_distrib]
    calc ∑ v ∈ l.toFinset, (potF (G.degree v) - potF (G.degree v - 2))
        = ∑ v ∈ l.toFinset, (potF (G.degree v) - potF ((removePacking G D).degree v)) := by
          refine Finset.sum_congr rfl fun v hv => by
            rw [hdeg_rem v, if_pos (List.mem_toFinset.mp hv)]
      _ ≤ ∑ v : V, (potF (G.degree v) - potF ((removePacking G D).degree v)) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun v => ?_
          rw [hdeg_rem v]
          split_ifs
          · exact sub_nonneg.mpr (potF_mono (Nat.sub_le _ _))
          · simp
  have hsum_lb : (1 : ℝ) / 600 ≤
      ∑ v ∈ l.toFinset, (potF (G.degree v) - potF (G.degree v - 2)) := by
    have hterm : ∀ v ∈ l.toFinset,
        vertWeight (G.degree v) / 600 ≤ potF (G.degree v) - potF (G.degree v - 2) := by
      intro v hv
      have hge := hdeg_ge2 v hv
      have hEq : vertWeight (G.degree v) / 600 =
          1 / ((G.degree v : ℝ) * (log2 ((G.degree v : ℝ) + 2)) ^ 2) := by
        unfold vertWeight; ring
      rw [hEq]
      exact potF_diff_two hge
    calc (1 : ℝ) / 600
        ≤ (∑ v ∈ l.toFinset, vertWeight (G.degree v)) / 600 :=
          div_le_div_of_nonneg_right hheavy (by norm_num)
      _ = ∑ v ∈ l.toFinset, (vertWeight (G.degree v) / 600) := Finset.sum_div _ _ _
      _ ≤ ∑ v ∈ l.toFinset, (potF (G.degree v) - potF (G.degree v - 2)) :=
          Finset.sum_le_sum hterm
  have hDcard : (D.card : ℝ) = 1 := by simp [D]
  rw [hDcard]
  linarith

open Classical in
/-- Case 3 (small `m ≤ m₀` fallback): given a nonempty subset `S' ⊆ U` of vertices of degree ≥ 2
whose closed neighborhood lies inside `U`, removing all edges incident to `S'` as single edges
drops every `v ∈ S'` to degree 0, yielding `|D| ≤ |U|^2 ≤ 12 * m₀ * ΔΦ` whenever `|U| < 6 * |S'|`
and `|U| ≤ m₀`. -/
lemma potential_step_small_set {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S' U : Finset V} {m₀ : ℕ}
    (hS'ne : S'.Nonempty)
    (hS'sub : S' ⊆ U)
    (hNsub : ∀ v ∈ S', ∀ w, G.Adj v w → w ∈ U)
    (hdeg2 : ∀ v ∈ S', 2 ≤ G.degree v)
    (hsize : (U.card : ℝ) < 6 * (S'.card : ℝ))
    (hUm₀ : U.card ≤ m₀) :
    ∃ D : Finset G.Subgraph, D.Nonempty ∧ IsCycleEdgePacking G D ∧
      (D.card : ℝ) ≤ 12 * (m₀ : ℝ) * (graphPhi G - graphPhi (removePacking G D)) := by
  let Hgraph : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ (u ∈ S' ∨ v ∈ S')
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless.irrefl := fun _ h => G.loopless.irrefl _ h.1 }
  have hHle : Hgraph ≤ G := fun _ _ h => h.1
  obtain ⟨D₀, hvalid₀, ⟨hpd₀, hu₀⟩, hcard₀⟩ := hasCycleEdgeDecomp_of_edgeFinset_card Hgraph
  let D := D₀.image (liftLESubgraph hHle)
  have hP : IsCycleEdgePacking G D := by
    refine ⟨?_, ?_⟩
    · intro H hH
      rcases Finset.mem_image.mp hH with ⟨H₀, hH₀, rfl⟩
      exact liftLESubgraph_isCycleOrEdge hHle (hvalid₀ H₀ hH₀)
    · intro H₁ hH₁ H₂ hH₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hH₁) with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hH₂) with ⟨B, hB, rfl⟩
      have hAB : A ≠ B := fun h => hne (by rw [h])
      change Disjoint (liftLESubgraph hHle A).edgeSet (liftLESubgraph hHle B).edgeSet
      rw [liftLESubgraph_edgeSet, liftLESubgraph_edgeSet]
      exact hpd₀ hA hB hAB
  have hunion : (⋃ H ∈ D, H.edgeSet) = Hgraph.edgeSet := by
    ext e
    simp only [Set.mem_iUnion, exists_prop, D]
    constructor
    · rintro ⟨H, hH, he⟩
      rcases Finset.mem_image.mp hH with ⟨A, hA, rfl⟩
      rw [← hu₀]
      exact Set.mem_biUnion hA he
    · intro he
      rw [← hu₀] at he
      rcases Set.mem_iUnion₂.mp he with ⟨A, hA, heA⟩
      exact ⟨liftLESubgraph hHle A, Finset.mem_image_of_mem _ hA, heA⟩
  have hDne : D.Nonempty := by
    obtain ⟨v, hv⟩ := hS'ne
    have hdeg_pos : 0 < (G.neighborFinset v).card := by
      have := hdeg2 v hv
      rw [SimpleGraph.degree] at this
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg_pos
    have hvw : s(v, w) ∈ Hgraph.edgeSet := ⟨(mem_neighborFinset G v w).mp hw, Or.inl hv⟩
    rw [← hunion] at hvw
    rcases Set.mem_iUnion₂.mp hvw with ⟨H, hH, _⟩
    exact ⟨H, hH⟩
  have hrem_zero : ∀ v ∈ S', (removePacking G D).degree v = 0 := by
    intro v hv
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_neighborFinset, removePacking, deleteEdges_adj] at hw
    apply hw.2
    rw [hunion]
    exact ⟨hw.1, Or.inl hv⟩
  have hdeg_le : ∀ v : V, (removePacking G D).degree v ≤ G.degree v := by
    intro v
    have hsum := degree_removePacking_add hP.2 v
    omega
  have hdiff_ge : (S'.card : ℝ) / 2 ≤ graphPhi G - graphPhi (removePacking G D) := by
    unfold graphPhi
    rw [← Finset.sum_sub_distrib]
    calc (S'.card : ℝ) / 2
        = ∑ _v ∈ S', ((1 : ℝ) / 2) := by simp [div_eq_mul_inv]
      _ ≤ ∑ v ∈ S', (potF (G.degree v) - potF ((removePacking G D).degree v)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [hrem_zero v hv, potF_zero, sub_zero]
          exact potF_ge_half (hdeg2 v hv)
      _ ≤ ∑ v : V, (potF (G.degree v) - potF ((removePacking G D).degree v)) :=
          Finset.sum_le_univ_sum_of_nonneg fun v =>
            sub_nonneg.mpr (potF_mono (hdeg_le v))
  have hH_le_ind : Hgraph ≤ inducedSubgraph G (U : Set V) := by
    intro u v ⟨huv, hmem⟩
    rcases hmem with hu | hv
    · exact ⟨hS'sub hu, hNsub u hu v huv, huv⟩
    · exact ⟨hNsub v hv u huv.symm, hS'sub hv, huv⟩
  have hedge_le : Hgraph.edgeFinset.card ≤ U.card * U.card := by
    have h1 : Hgraph.edgeFinset.card ≤ (inducedSubgraph G (U : Set V)).edgeFinset.card :=
      Finset.card_le_card (fun e he =>
        mem_edgeFinset.mpr (edgeSet_mono hH_le_ind (mem_edgeFinset.mp he)))
    have h2 := cutEdges_self_eq_twice_induced G U
    have h3 := cutEdges_le_mul G U U
    omega
  have hDcard_le : D.card ≤ U.card * U.card := by
    calc D.card ≤ D₀.card := Finset.card_image_le
      _ ≤ Hgraph.edgeFinset.card := by convert hcard₀
      _ ≤ U.card * U.card := hedge_le
  refine ⟨D, hDne, hP, ?_⟩
  have hDcardR : (D.card : ℝ) ≤ (U.card : ℝ) * (U.card : ℝ) := by exact_mod_cast hDcard_le
  have hUm₀R : (U.card : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hUm₀
  have hS'pos : (0 : ℝ) ≤ (S'.card : ℝ) := Nat.cast_nonneg _
  have hUpos : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
  nlinarith

end StrongInduction

end Erdos184
