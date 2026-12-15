import Submission.Basic
import Submission.Potential

/-!
# Weighted Pósa Lemma and Core Peeling for Erdős Problem 184

Proves:
1. `weighted_posa`: Given a graph `G` with `G.edgeSet.Nonempty`, no isolated-adjacent vertices of
   degree 1 (`∀ v, G.degree v = 0 ∨ 2 ≤ G.degree v`), positive vertex weights `w : V → ℝ`, and no
   simple cycle `C` of total weight `≥ 1`, there exists a nonempty set `S : Finset V` such that
   letting `U = S ∪ N_G(S)`:
   - `∀ v ∈ S, 2 ≤ G.degree v`
   - `U.card < 3 * S.card`
   - `∑ v ∈ U, w v < 1`
2. `weighted_posa_core_peeling`: Applying `weighted_posa` with `w v = vertWeight (G.degree v)`,
   Markov filtering (`S'`), and minimum-degree core peeling at threshold `c' * m`
   (`c' = 1 / (log2 (m + 2))^2`) produces sets `S' ⊆ U`, `V_core ⊆ U`, `W = U \ V_core`, and
   the subgraph `H` of edges incident to `S'` satisfying:
   - `m = U.card`, `m < 6 * S'.card`
   - `∀ v ∈ S', ∀ w, G.Adj v w → w ∈ U`
   - `∀ v ∈ S', 2 ≤ G.degree v`
   - `(m : ℝ) / 7 < ((S' ∩ V_core).card : ℝ)`
   - `∀ v ∈ V_core, c' * (m : ℝ) ≤ ((H.neighborFinset v ∩ V_core).card : ℝ)`
-/

open SimpleGraph Finset

namespace Erdos184

section WeightedPosa

/-- One elementary Pósa rotation: given a list `p` and an index `j` with `j + 2 ≤ p.length`
such that `G.Adj p.getLast p[j]`, reverse the suffix after index `j`. -/
def PosaStep {V : Type*} (G : SimpleGraph V) (p q : List V) : Prop :=
  ∃ (hp : p ≠ []) (j : ℕ) (hj : j + 2 ≤ p.length),
    G.Adj (p.getLast hp) (p[j]'(by omega)) ∧
    q = p.take (j + 1) ++ (p.drop (j + 1)).reverse

private lemma posaStep_length {V : Type*} {G : SimpleGraph V} {p q : List V}
    (h : PosaStep G p q) : q.length = p.length := by
  rcases h with ⟨_, j, hj, _, rfl⟩
  simp only [List.length_append, List.length_take, List.length_reverse, List.length_drop]
  omega

private lemma posaStep_ne_nil {V : Type*} {G : SimpleGraph V} {p q : List V}
    (h : PosaStep G p q) : q ≠ [] := by
  rcases h with ⟨hp, j, hj, _, rfl⟩
  intro heq
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_take, List.length_reverse, List.length_drop,
    List.length_nil] at hlen
  omega

private lemma posaStep_perm {V : Type*} {G : SimpleGraph V} {p q : List V}
    (h : PosaStep G p q) : q.Perm p := by
  rcases h with ⟨_, j, _, _, rfl⟩
  exact (List.Perm.append_left _ (List.reverse_perm _)).trans
    (by rw [List.take_append_drop])

private lemma posaStep_nodup {V : Type*} {G : SimpleGraph V} {p q : List V}
    (h : PosaStep G p q) (hn : p.Nodup) : q.Nodup :=
  (posaStep_perm h).nodup_iff.mpr hn

private lemma posaStep_head {V : Type*} {G : SimpleGraph V} {p q : List V}
    (h : PosaStep G p q) (hp : p ≠ []) (hq : q ≠ []) : q.head hq = p.head hp := by
  rcases h with ⟨_, j, hj, _, rfl⟩
  have htake_ne : p.take (j + 1) ≠ [] := by
    intro heq
    have := congrArg List.length heq
    simp only [List.length_take, List.length_nil] at this
    omega
  rw [List.head_append_of_ne_nil htake_ne]
  rw [List.head_eq_getElem_zero htake_ne, List.head_eq_getElem_zero hp]
  simp

private lemma posaStep_getLast_eq {V : Type*} {p : List V}
    (j : ℕ) (hj : j + 2 ≤ p.length)
    (hq : p.take (j + 1) ++ (p.drop (j + 1)).reverse ≠ []) :
    (p.take (j + 1) ++ (p.drop (j + 1)).reverse).getLast hq = p[j + 1]'(by omega) := by
  have hdrop_ne : p.drop (j + 1) ≠ [] := by
    intro heq
    have := congrArg List.length heq
    simp only [List.length_drop, List.length_nil] at this
    omega
  have hrev_ne : (p.drop (j + 1)).reverse ≠ [] := by simp [hdrop_ne]
  rw [List.getLast_append_of_ne_nil _ hrev_ne, List.getLast_reverse]
  rw [List.head_eq_getElem_zero hdrop_ne]
  simp

private lemma posaStep_isChain {V : Type*} {G : SimpleGraph V} {p q : List V}
    (h : PosaStep G p q) (hc : p.IsChain G.Adj) : q.IsChain G.Adj := by
  rcases h with ⟨hp, j, hj, hadj, rfl⟩
  have hsplit : p = p.take (j + 1) ++ p.drop (j + 1) := (List.take_append_drop (j + 1) p).symm
  have hc_split := hc
  rw [hsplit, List.isChain_append] at hc_split
  have htake_ne : p.take (j + 1) ≠ [] := by
    intro heq; have hlen := congrArg List.length heq
    simp only [List.length_take, List.length_nil] at hlen; omega
  have hdrop_ne : p.drop (j + 1) ≠ [] := by
    intro heq; have hlen := congrArg List.length heq
    simp only [List.length_drop, List.length_nil] at hlen; omega
  have hrev_ne : (p.drop (j + 1)).reverse ≠ [] := by simp [hdrop_ne]
  rw [List.isChain_append]
  refine ⟨hc_split.1, isChain_reverse_of_symm (fun _ _ h => h.symm) hc_split.2.1, ?_⟩
  intro x hx y hy
  rw [List.getLast?_eq_some_getLast htake_ne, Option.mem_def, Option.some.injEq] at hx
  rw [List.head?_eq_some_head hrev_ne, Option.mem_def, Option.some.injEq] at hy
  have hx' : x = p[j]'(by omega) := by
    rw [← hx, List.getLast_eq_getElem htake_ne]
    have hlen : (p.take (j + 1)).length = j + 1 := by simp [List.length_take]; omega
    simp [hlen]
  have hy' : y = p.getLast hp := by
    rw [← hy, List.head_reverse hrev_ne]
    rw [List.getLast_eq_getElem hdrop_ne, List.getLast_eq_getElem hp]
    simp only [List.getElem_drop, List.length_drop]
    congr 1; omega
  rw [hx', hy']
  exact hadj.symm

private lemma mem_listEdges_of_posaStep {V : Type*} {p : List V}
    (j : ℕ) (hj : j + 2 ≤ p.length) {e : Sym2 V}
    (he : e ∈ listEdges p) (hne : e ≠ s(p[j]'(by omega), p[j + 1]'(by omega))) :
    e ∈ listEdges (p.take (j + 1) ++ (p.drop (j + 1)).reverse) := by
  rcases mem_listEdges_iff.mp he with ⟨i, hi, rfl⟩
  have htake_len : (p.take (j + 1)).length = j + 1 := by simp [List.length_take]; omega
  have hdrop_len : (p.drop (j + 1)).length = p.length - (j + 1) := List.length_drop
  let q := p.take (j + 1) ++ (p.drop (j + 1)).reverse
  have hq_len : q.length = p.length := by
    simp only [q, List.length_append, htake_len, List.length_reverse, hdrop_len]; omega
  change s(p[i], p[i + 1]) ∈ listEdges q
  by_cases hij : i < j
  · rw [mem_listEdges_iff]
    refine ⟨i, by omega, ?_⟩
    have h1 : q[i]'(by omega) = p[i]'(by omega) := by
      simp only [q, List.getElem_append_left (show i < (p.take (j + 1)).length by omega),
        List.getElem_take]
    have h2 : q[i + 1]'(by omega) = p[i + 1]'(by omega) := by
      simp only [q, List.getElem_append_left (show i + 1 < (p.take (j + 1)).length by omega),
        List.getElem_take]
    rw [h1, h2]
  · have hij_gt : j < i := by
      rcases lt_or_eq_of_le (Nat.not_lt.mp hij) with hlt | rfl
      · exact hlt
      · exact False.elim (hne rfl)
    rw [mem_listEdges_iff]
    let k := p.length - 1 - (i - j)
    have hk_ge : j + 1 ≤ k := by omega
    have hk_lt : k + 1 < q.length := by omega
    refine ⟨k, hk_lt, ?_⟩
    have h1 : q[k]'(by omega) = p[i + 1]'(by omega) := by
      simp only [q]
      rw [List.getElem_append_right (by omega), List.getElem_reverse, List.getElem_drop]
      congr 1; simp only [htake_len, hdrop_len]; omega
    have h2 : q[k + 1]'(by omega) = p[i]'(by omega) := by
      simp only [q]
      rw [List.getElem_append_right (by omega), List.getElem_reverse, List.getElem_drop]
      congr 1; simp only [htake_len, hdrop_len]; omega
    rw [h1, h2, Sym2.eq_swap]

private lemma take_eq_of_posaStep {V : Type*} {p q : List V}
    {m : ℕ} (j : ℕ) (hj : j + 2 ≤ p.length)
    (hm : m ≤ j + 1) (hq : q = p.take (j + 1) ++ (p.drop (j + 1)).reverse) :
    q.take m = p.take m := by
  subst hq
  rw [List.take_append_of_le_length (by simp [List.length_take]; omega), List.take_take,
    Nat.min_eq_left hm]

private lemma listEdges_incident_to_getElem {V : Type*} {l : List V} (hn : l.Nodup)
    {k : ℕ} (hk : k < l.length) {y : V} (he : s(l[k], y) ∈ listEdges l) :
    (∃ h : 0 < k, y = l[k - 1]'(by omega)) ∨ (∃ h : k + 1 < l.length, y = l[k + 1]'h) := by
  rcases mem_listEdges_iff.mp he with ⟨i, hi, hpair⟩
  rw [Sym2.eq_iff] at hpair
  have hinj := List.nodup_iff_injective_getElem.mp hn
  rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have hki : k = i := congrArg Fin.val (hinj (a₁ := ⟨k, hk⟩) (a₂ := ⟨i, by omega⟩) hA)
    right
    refine ⟨by omega, ?_⟩
    subst hki
    exact hB
  · have hki : k = i + 1 := congrArg Fin.val (hinj (a₁ := ⟨k, hk⟩) (a₂ := ⟨i + 1, hi⟩) hA)
    left
    refine ⟨by omega, ?_⟩
    have hi_eq : i = k - 1 := by omega
    subst hi_eq
    exact hB

open Classical in
/-- **Weighted Pósa Lemma**:
Given a graph `G` with at least one edge, no vertices of degree 1 (`∀ v, deg v = 0 ∨ 2 ≤ deg v`),
strictly positive weights `w : V → ℝ`, and no simple cycle of total weight `≥ 1`, there exists a
nonempty set `S : Finset V` such that for `U = S ∪ N_G(S)`:
- every `v ∈ S` has `2 ≤ G.degree v`,
- `U.card < 3 * S.card`,
- `∑ v ∈ U, w v < 1`. -/
theorem weighted_posa {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hneE : G.edgeSet.Nonempty)
    (hmin : ∀ v : V, G.degree v = 0 ∨ 2 ≤ G.degree v)
    (w : V → ℝ) (hw : ∀ v : V, 0 < w v)
    (hnocyc : ∀ l : List V, (hl : l ≠ []) → l.Nodup → l.IsChain G.Adj → 3 ≤ l.length →
      G.Adj (l.getLast hl) (l.head hl) → ∑ v ∈ l.toFinset, w v < 1) :
    ∃ S : Finset V, S.Nonempty ∧
      (∀ v ∈ S, 2 ≤ G.degree v) ∧
      let N_S := Finset.univ.filter (fun u => ∃ v ∈ S, G.Adj v u)
      let U := S ∪ N_S
      U.card < 3 * S.card ∧
      ∑ v ∈ U, w v < 1 := by
  -- Step 1: Pick a simple path `P₀` of length ≥ 2 maximizing `∑ v ∈ P₀.toFinset, w v`.
  -- Build the finite set of all valid simple paths of length ≥ 2 (length ≤ |V|).
  have hex_path : ∃ p : List V, 2 ≤ p.length ∧ p.Nodup ∧ p.IsChain G.Adj := by
    obtain ⟨e, he⟩ := hneE
    induction e using Sym2.ind with
    | _ a b =>
      refine ⟨[a, b], by simp, ?_, ?_⟩
      · simp [he.ne]
      · exact List.isChain_pair.mpr he
  -- Maximize path weight among all valid simple paths by considering their vertex Finsets.
  let validSets : Finset (Finset V) :=
    Finset.univ.filter (fun A : Finset V =>
      ∃ p : List V, 2 ≤ p.length ∧ p.Nodup ∧ p.IsChain G.Adj ∧ p.toFinset = A)
  have hvalid_ne : validSets.Nonempty := by
    rcases hex_path with ⟨p, hlen, hn, hc⟩
    exact ⟨p.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hlen, hn, hc, rfl⟩⟩
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ :=
    Finset.exists_max_image validSets (fun A => ∑ v ∈ A, w v) hvalid_ne
  obtain ⟨P₀, hP₀_len, hP₀_nodup, hP₀_chain, hP₀_set⟩ := (Finset.mem_filter.mp hA₀_mem).2
  have hP₀_ne : P₀ ≠ [] := by intro h; simp [h] at hP₀_len
  have hP₀_max : ∀ p : List V, 2 ≤ p.length → p.Nodup → p.IsChain G.Adj →
      ∑ v ∈ p.toFinset, w v ≤ ∑ v ∈ P₀.toFinset, w v := by
    intro p hlen hn hc
    rw [hP₀_set]
    exact hA₀_max p.toFinset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hlen, hn, hc, rfl⟩)
  -- Step 2: Reachable paths under Pósa rotations and endpoint set `S`.
  let Reach : List V → Prop := Relation.ReflTransGen (PosaStep G) P₀
  have hReach_props : ∀ q : List V, Reach q →
      q.length = P₀.length ∧ q.Perm P₀ ∧ q.Nodup ∧ q.IsChain G.Adj ∧
      (∀ hq : q ≠ [], q.head hq = P₀.head hP₀_ne) := by
    intro q hq
    induction hq with
    | refl => exact ⟨rfl, List.Perm.refl _, hP₀_nodup, hP₀_chain, fun _ => rfl⟩
    | @tail b c _ hstep ih =>
      rcases ih with ⟨hlen, hperm, hnd, hch, hhd⟩
      have hne_b : b ≠ [] := by intro h; simp [h] at hlen; omega
      refine ⟨(posaStep_length hstep).trans hlen, (posaStep_perm hstep).trans hperm,
        posaStep_nodup hstep hnd, posaStep_isChain hstep hch, ?_⟩
      intro hq_ne
      exact (posaStep_head hstep hne_b hq_ne).trans (hhd hne_b)
  let S : Finset V := Finset.univ.filter (fun v => ∃ q : List V, Reach q ∧ q.getLast? = some v)
  let N_S : Finset V := Finset.univ.filter (fun u => ∃ v ∈ S, G.Adj v u)
  let U : Finset V := S ∪ N_S
  have hlast_mem_S : P₀.getLast hP₀_ne ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, P₀, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP₀_ne⟩
  have hS_ne : S.Nonempty := ⟨P₀.getLast hP₀_ne, hlast_mem_S⟩
  have hS_sub_P₀ : S ⊆ P₀.toFinset := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨q, hqR, hqlast⟩
    have hperm := (hReach_props q hqR).2.1
    have hq_ne : q ≠ [] := by intro h; simp [h] at hqlast
    have hvq : v ∈ q := by
      rw [List.getLast?_eq_some_getLast hq_ne, Option.some.injEq] at hqlast
      rw [← hqlast]
      exact List.getLast_mem hq_ne
    exact List.mem_toFinset.mpr (hperm.subset hvq)
  -- Every vertex on `P₀` has degree ≥ 2 (since `2 ≤ P₀.length` and `P₀.IsChain G.Adj`).
  have hP₀_deg2 : ∀ v ∈ P₀, 2 ≤ G.degree v := by
    intro v hv
    rcases hmin v with h0 | h2
    · exfalso
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hdeg_pos : 0 < G.degree (P₀[i]'hi) := by
        rw [SimpleGraph.degree]
        by_cases hlast : i + 1 < P₀.length
        · have hadj := List.isChain_iff_getElem.mp hP₀_chain i hlast
          exact Finset.card_pos.mpr ⟨P₀[i + 1], (mem_neighborFinset G _ _).mpr hadj⟩
        · have hpos : 0 < i := by omega
          have hadj := List.isChain_iff_getElem.mp hP₀_chain (i - 1) (by omega)
          have heq : P₀[i - 1 + 1]'(by omega) = P₀[i]'hi := by congr 1; omega
          rw [heq] at hadj
          exact Finset.card_pos.mpr ⟨P₀[i - 1], (mem_neighborFinset G _ _).mpr hadj.symm⟩
      omega
    · exact h2
  have hS_deg2 : ∀ v ∈ S, 2 ≤ G.degree v :=
    fun v hv => hP₀_deg2 v (List.mem_toFinset.mp (hS_sub_P₀ hv))
  -- Step 3: Maximality implies `N_S ⊆ P₀.toFinset`.
  have hN_sub_P₀ : N_S ⊆ P₀.toFinset := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨v, hvS, hvy⟩
    rcases (Finset.mem_filter.mp hvS).2 with ⟨q, hqR, hqlast⟩
    rcases hReach_props q hqR with ⟨hqlen, hqperm, hqnd, hqch, _⟩
    have hq_ne : q ≠ [] := by intro h; simp [h] at hqlast
    have hqv : q.getLast hq_ne = v := by
      rw [List.getLast?_eq_some_getLast hq_ne, Option.some.injEq] at hqlast
      exact hqlast
    by_contra hy_not
    have hy_not_q : y ∉ q := fun h => hy_not (List.mem_toFinset.mpr (hqperm.subset h))
    have hqy_nd : (q ++ [y]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hqnd, List.nodup_singleton y, fun a ha b hb hab => by
        rw [List.mem_singleton] at hb; subst hb; subst hab; exact hy_not_q ha⟩
    have hqy_ch : (q ++ [y]).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hqch, List.isChain_singleton y, ?_⟩
      intro a ha b hb
      rw [List.getLast?_eq_some_getLast hq_ne, Option.mem_def, Option.some.injEq] at ha
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      rw [← ha, ← hb, hqv]
      exact hvy
    have hqy_le := hP₀_max (q ++ [y]) (by simp; omega) hqy_nd hqy_ch
    have hq_set : q.toFinset = P₀.toFinset := by
      ext x; simp only [List.mem_toFinset]; exact hqperm.mem_iff
    have hqy_set : (q ++ [y]).toFinset = insert y P₀.toFinset := by
      ext x; simp [List.mem_toFinset, hqperm.mem_iff]
    rw [hqy_set, Finset.sum_insert hy_not] at hqy_le
    linarith [hw y]
  -- Step 4: Minimum index `i*` on `P₀` belonging to `N_S`.
  have hNS_ne : N_S.Nonempty := by
    obtain ⟨v, hvS⟩ := hS_ne
    have hdeg2 := hS_deg2 v hvS
    have hpos : 0 < (G.neighborFinset v).card := by rw [← SimpleGraph.degree]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvS, (mem_neighborFinset G v u).mp hu⟩⟩
  have hex_idx : ∃ i : ℕ, ∃ hi : i < P₀.length, P₀[i]'hi ∈ N_S := by
    obtain ⟨u, hu⟩ := hNS_ne
    have huP₀ : u ∈ P₀ := List.mem_toFinset.mp (hN_sub_P₀ hu)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem huP₀
    exact ⟨i, hi, hu⟩
  let iStar : ℕ := Nat.find hex_idx
  have hiStar_spec : ∃ hi : iStar < P₀.length, P₀[iStar]'hi ∈ N_S := Nat.find_spec hex_idx
  have hiStar_lt : iStar < P₀.length := hiStar_spec.1
  have hiStar_mem : P₀[iStar]'hiStar_lt ∈ N_S := hiStar_spec.2
  have hiStar_min : ∀ j (hj : j < P₀.length), P₀[j]'hj ∈ N_S → iStar ≤ j :=
    fun j hj hmem => Nat.find_min' hex_idx ⟨hj, hmem⟩
  -- Every reachable path `q` fixes `P₀.take (iStar + 1)`.
  have hReach_take : ∀ q : List V, Reach q → q.take (iStar + 1) = P₀.take (iStar + 1) := by
    intro q hqR
    induction hqR with
    | refl => rfl
    | @tail p q hpR hstep ih =>
      rcases hstep with ⟨hp_ne, j, hj, hadj, hq_eq⟩
      have hplen := (hReach_props p hpR).1
      have hp_last_S : p.getLast hp_ne ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hpR, List.getLast?_eq_some_getLast hp_ne⟩
      have hpj_NS : p[j]'(by omega) ∈ N_S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.getLast hp_ne, hp_last_S, hadj⟩
      have hiStar_le_j : iStar ≤ j := by
        by_contra hlt
        have hj_lt : j < iStar := Nat.lt_of_not_ge hlt
        have hget : p[j]'(by omega) = P₀[j]'(by omega) := by
          have h1 : (p.take (iStar + 1))[j]'(by simp [List.length_take]; omega) = p[j]'(by omega) :=
            List.getElem_take
          have h2 : (P₀.take (iStar + 1))[j]'(by simp [List.length_take]; omega) =
              P₀[j]'(by omega) := List.getElem_take
          rw [← h1, ← h2]
          congr 1
        rw [hget] at hpj_NS
        have := hiStar_min j (by omega) hpj_NS
        omega
      rw [take_eq_of_posaStep j hj (by omega) hq_eq, ih]
  -- Step 5: Show `∑ v ∈ U, w v < 1` via the cycle `q.drop iStar`.
  have hsum_lt_one : ∑ v ∈ U, w v < 1 := by
    rcases (Finset.mem_filter.mp hiStar_mem).2 with ⟨xStar, hxStar_S, hxStar_adj⟩
    rcases (Finset.mem_filter.mp hxStar_S).2 with ⟨qStar, hqStar_R, hqStar_last⟩
    rcases hReach_props qStar hqStar_R with ⟨hqlen, hqperm, hqnd, hqch, _⟩
    have hq_ne : qStar ≠ [] := by intro h; simp [h] at hqStar_last
    have hq_take := hReach_take qStar hqStar_R
    have hqlast_eq : qStar.getLast hq_ne = xStar := by
      rw [List.getLast?_eq_some_getLast hq_ne, Option.some.injEq] at hqStar_last
      exact hqStar_last
    let C := qStar.drop iStar
    have hC_len_eq : C.length = P₀.length - iStar := by simp [C, List.length_drop, hqlen]
    have hC_head_eq : ∀ hC : C ≠ [], C.head hC = P₀[iStar]'hiStar_lt := by
      intro hC
      rw [List.head_eq_getElem_zero hC]
      simp only [C, List.getElem_drop, Nat.add_zero]
      have h1 : (qStar.take (iStar + 1))[iStar]'(by simp [List.length_take]; omega) =
          qStar[iStar]'(by omega) := List.getElem_take
      have h2 : (P₀.take (iStar + 1))[iStar]'(by simp [List.length_take]; omega) =
          P₀[iStar]'hiStar_lt := List.getElem_take
      rw [← h1, ← h2]; congr 1
    -- `3 ≤ C.length`: since `deg(xStar) ≥ 2`, `xStar` has a neighbor other than `P₀[iStar]`,
    -- which must lie in `P₀` at an index `> iStar` and `< P₀.length - 1` (or `≠ iStar` and `≠ last`).
    have hC_len3 : 3 ≤ C.length := by
      have hdeg2 := hS_deg2 xStar hxStar_S
      have hcard : 2 ≤ (G.neighborFinset xStar).card := hdeg2
      have hex_other : ∃ y ∈ G.neighborFinset xStar, y ≠ P₀[iStar]'hiStar_lt := by
        by_contra h
        push Not at h
        have hsub : G.neighborFinset xStar ⊆ {P₀[iStar]'hiStar_lt} := fun y hy =>
          Finset.mem_singleton.mpr (h y hy)
        have := Finset.card_le_card hsub
        simp at this
        omega
      obtain ⟨y, hy_mem, hy_ne⟩ := hex_other
      have hy_adj : G.Adj xStar y := (mem_neighborFinset G xStar y).mp hy_mem
      have hy_NS : y ∈ N_S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, xStar, hxStar_S, hy_adj⟩
      have hy_P₀ : y ∈ P₀ := List.mem_toFinset.mp (hN_sub_P₀ hy_NS)
      obtain ⟨jy, hjy, rfl⟩ := List.getElem_of_mem hy_P₀
      have hi_le_jy : iStar ≤ jy := hiStar_min jy hjy hy_NS
      have hi_lt_jy : iStar < jy := by
        rcases lt_or_eq_of_le hi_le_jy with hlt | heq
        · exact hlt
        · exact False.elim (hy_ne (by congr 1; exact heq.symm))
      -- Also `xStar` itself is in `P₀` at some index `jx` with `jx ≠ jy` and `jx ≠ iStar`,
      -- and `xStar ∈ P₀.drop iStar` so `iStar ≤ jx`!
      have hx_P₀ : xStar ∈ P₀ := List.mem_toFinset.mp (hS_sub_P₀ hxStar_S)
      obtain ⟨jx, hjx, hxj_eq⟩ := List.getElem_of_mem hx_P₀
      have hxj_ne_jy : jx ≠ jy := by
        intro heq; subst heq; rw [hxj_eq] at hy_adj; exact G.loopless.irrefl _ hy_adj
      have hxj_ne_i : jx ≠ iStar := by
        intro heq; subst heq; rw [hxj_eq] at hxStar_adj; exact G.loopless.irrefl _ hxStar_adj
      have hi_lt_jx : iStar < jx := by
        by_contra hnot
        have hjx_lt : jx < iStar := by omega
        -- Then `xStar = P₀[jx] = qStar[jx]` and also `xStar = qStar[qStar.length - 1]`,
        -- contradicting `qStar.Nodup`!
        have hq_jx : qStar[jx]'(by omega) = P₀[jx]'hjx := by
          have h1 : (qStar.take (iStar + 1))[jx]'(by simp [List.length_take]; omega) =
              qStar[jx]'(by omega) := List.getElem_take
          have h2 : (P₀.take (iStar + 1))[jx]'(by simp [List.length_take]; omega) =
              P₀[jx]'hjx := List.getElem_take
          rw [← h1, ← h2]; congr 1
        have hq_last : qStar[qStar.length - 1]'(by omega) = P₀[jx]'hjx := by
          rw [← List.getLast_eq_getElem hq_ne, hqlast_eq, hxj_eq]
        have hinj := List.nodup_iff_injective_getElem.mp hqnd
        have heq_idx := congrArg Fin.val
          (hinj (a₁ := ⟨jx, by omega⟩) (a₂ := ⟨qStar.length - 1, by omega⟩) (hq_jx.trans hq_last.symm))
        dsimp at heq_idx
        omega
      omega
    have hC_ne : C ≠ [] := by intro h; simp [h] at hC_len3
    have hC_nd : C.Nodup := by
      have hsp := (List.take_append_drop iStar qStar).symm
      rw [hsp, List.nodup_append] at hqnd
      exact hqnd.2.1
    have hC_ch : C.IsChain G.Adj := by
      have hsp := (List.take_append_drop iStar qStar).symm
      rw [hsp, List.isChain_append] at hqch
      exact hqch.2.1
    have hC_last : C.getLast hC_ne = xStar := by
      rw [← hqlast_eq]
      simp only [C, List.getLast_eq_getElem, List.getElem_drop, List.length_drop]
      congr 1; omega
    have hC_close : G.Adj (C.getLast hC_ne) (C.head hC_ne) := by
      rw [hC_last, hC_head_eq hC_ne]
      exact hxStar_adj
    have hC_lt : ∑ v ∈ C.toFinset, w v < 1 := hnocyc C hC_ne hC_nd hC_ch hC_len3 hC_close
    -- Show `U ⊆ C.toFinset`:
    have hC_eq_P₀_drop : C.toFinset = (P₀.drop iStar).toFinset := by
      have htake_i : qStar.take iStar = P₀.take iStar := by
        calc qStar.take iStar = (qStar.take (iStar + 1)).take iStar := by
              rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
          _ = (P₀.take (iStar + 1)).take iStar := by rw [hq_take]
          _ = P₀.take iStar := by rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
      have hperm_drop : (qStar.drop iStar).Perm (P₀.drop iStar) := by
        have h1 : (qStar.take iStar ++ qStar.drop iStar).Perm (P₀.take iStar ++ P₀.drop iStar) := by
          rw [List.take_append_drop, List.take_append_drop]; exact hqperm
        rw [htake_i] at h1
        exact (List.perm_append_left_iff _).mp h1
      ext x; simp only [C, List.mem_toFinset]; exact hperm_drop.mem_iff
    have hU_sub_C : U ⊆ C.toFinset := by
      rw [hC_eq_P₀_drop]
      intro v hv
      rw [List.mem_toFinset]
      rcases Finset.mem_union.mp hv with hvS | hvN
      · -- `v ∈ S`: `v = q.getLast` for some `q` with `Reach q`, cannot lie in `P₀.take iStar`
        rcases (Finset.mem_filter.mp hvS).2 with ⟨q, hqR, hql⟩
        rcases hReach_props q hqR with ⟨hqlen', hqperm', hqnd', _, _⟩
        have hq_ne' : q ≠ [] := by intro h; simp [h] at hql
        have hq_take' := hReach_take q hqR
        have hv_P₀ : v ∈ P₀ := List.mem_toFinset.mp (hS_sub_P₀ hvS)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv_P₀
        have hi_le_j : iStar ≤ j := by
          by_contra hlt
          have hj_lt : j < iStar := Nat.lt_of_not_ge hlt
          have h1 : q[j]'(by omega) = P₀[j]'hj := by
            have ha : (q.take (iStar + 1))[j]'(by simp [List.length_take]; omega) =
                q[j]'(by omega) := List.getElem_take
            have hb : (P₀.take (iStar + 1))[j]'(by simp [List.length_take]; omega) =
                P₀[j]'hj := List.getElem_take
            rw [← ha, ← hb]; congr 1
          have h2 : q[q.length - 1]'(by omega) = P₀[j]'hj := by
            rw [← List.getLast_eq_getElem hq_ne']
            rw [List.getLast?_eq_some_getLast hq_ne', Option.some.injEq] at hql
            exact hql
          have hinj := List.nodup_iff_injective_getElem.mp hqnd'
          have heq_idx := congrArg Fin.val
            (hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨q.length - 1, by omega⟩) (h1.trans h2.symm))
          dsimp at heq_idx
          omega
        have hmem_drop : P₀[j]'hj = (P₀.drop iStar)[j - iStar]'(by simp; omega) := by
          simp only [List.getElem_drop]; congr 1; omega
        rw [hmem_drop]
        exact List.getElem_mem _
      · -- `v ∈ N_S`: index `j` of `v` in `P₀` satisfies `iStar ≤ j` by minimality of `iStar`!
        have hv_P₀ : v ∈ P₀ := List.mem_toFinset.mp (hN_sub_P₀ hvN)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv_P₀
        have hi_le_j : iStar ≤ j := hiStar_min j hj hvN
        have hmem_drop : P₀[j]'hj = (P₀.drop iStar)[j - iStar]'(by simp; omega) := by
          simp only [List.getElem_drop]; congr 1; omega
        rw [hmem_drop]
        exact List.getElem_mem _
    calc ∑ v ∈ U, w v ≤ ∑ v ∈ C.toFinset, w v :=
          Finset.sum_le_sum_of_subset_of_nonneg hU_sub_C (fun v _ _ => le_of_lt (hw v))
      _ < 1 := hC_lt
  -- Step 6: Unbroken-edge invariant and `U.card < 3 * S.card`.
  have hunbroken : ∀ q : List V, Reach q → ∀ a b : V,
      s(a, b) ∈ listEdges P₀ → a ∉ S → b ∉ S → s(a, b) ∈ listEdges q := by
    intro q hqR a b hab ha hb
    induction hqR with
    | refl => exact hab
    | @tail p q' hpR hstep ih =>
      rcases hstep with ⟨hp_ne, j, hj, hadj, hq_eq⟩
      rw [hq_eq]
      refine mem_listEdges_of_posaStep j hj ih ?_
      intro heq
      have hlast_q' : q'.getLast (posaStep_ne_nil ⟨hp_ne, j, hj, hadj, hq_eq⟩) =
          p[j + 1]'(by omega) := by
        subst hq_eq
        exact posaStep_getLast_eq j hj _
      have hpj1_S : p[j + 1]'(by omega) ∈ S := by
        rw [← hlast_q']
        have hq'_R : Reach q' := Relation.ReflTransGen.tail hpR ⟨hp_ne, j, hj, hadj, hq_eq⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q', hq'_R,
          List.getLast?_eq_some_getLast _⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hb hpj1_S
      · exact ha hpj1_S
  -- Every `v ∈ N_S \ S` is adjacent on `P₀` to some vertex in `S`.
  have hNS_adj_P₀ : ∀ v ∈ N_S \ S,
      ∃ (j : ℕ) (hj : j < P₀.length), P₀[j]'hj = v ∧
        ((∃ h1 : 0 < j, P₀[j - 1]'(by omega) ∈ S) ∨
         (∃ h2 : j + 1 < P₀.length, P₀[j + 1]'h2 ∈ S)) := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    rcases hv with ⟨hvNS, hvNotS⟩
    have hvP₀ : v ∈ P₀ := List.mem_toFinset.mp (hN_sub_P₀ hvNS)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvP₀
    refine ⟨j, hj, rfl, ?_⟩
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hleft, hright⟩
    -- Pick `x ∈ S` adjacent to `P₀[j]`, and `q` with `Reach q` ending at `x`.
    rcases (Finset.mem_filter.mp hvNS).2 with ⟨x, hxS, hxv⟩
    rcases (Finset.mem_filter.mp hxS).2 with ⟨q, hqR, hql⟩
    rcases hReach_props q hqR with ⟨hqlen, hqperm, hqnd, _, hqhd⟩
    have hq_ne : q ≠ [] := by intro h; simp [h] at hql
    have hql_eq : q.getLast hq_ne = x := by
      rw [List.getLast?_eq_some_getLast hq_ne, Option.some.injEq] at hql; exact hql
    have hv_q : P₀[j]'hj ∈ q := hqperm.symm.subset (List.getElem_mem hj)
    obtain ⟨k, hk, hqk⟩ := List.getElem_of_mem hv_q
    have hk_lt_last : k + 1 < q.length := by
      by_contra hge
      have hk_eq : k = q.length - 1 := by omega
      have : P₀[j]'hj = x := by
        rw [← hqk, ← hql_eq, List.getLast_eq_getElem hq_ne]
        congr 1
      exact hvNotS (this ▸ hxS)
    -- Show `q[k + 1] ∈ S`:
    have hqk1_S : q[k + 1]'hk_lt_last ∈ S := by
      by_cases hk2 : k + 2 ≤ q.length
      · have hadj_k : G.Adj (q.getLast hq_ne) (q[k]'hk) := by rw [hql_eq, hqk]; exact hxv
        let q' := q.take (k + 1) ++ (q.drop (k + 1)).reverse
        have hstep : PosaStep G q q' := ⟨hq_ne, k, hk2, hadj_k, rfl⟩
        have hq'R : Reach q' := Relation.ReflTransGen.tail hqR hstep
        have hq'_ne : q' ≠ [] := posaStep_ne_nil hstep
        have hq'_last : q'.getLast hq'_ne = q[k + 1]'hk_lt_last :=
          posaStep_getLast_eq k hk2 hq'_ne
        rw [← hq'_last]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q', hq'R,
          List.getLast?_eq_some_getLast hq'_ne⟩
      · have hkeq : k + 1 = q.length - 1 := by omega
        have : q[k + 1]'hk_lt_last = x := by
          rw [← hql_eq, List.getLast_eq_getElem hq_ne]; congr 1
        rw [this]; exact hxS
    -- Show `j < P₀.length - 1` (since `P₀.getLast ∈ S` and `P₀[j] ∉ S`):
    have hj_lt_last : j + 1 < P₀.length := by
      by_contra hge
      have hjeq : j = P₀.length - 1 := by omega
      have : P₀[j]'hj = P₀.getLast hP₀_ne := by
        rw [List.getLast_eq_getElem hP₀_ne]; congr 1
      exact hvNotS (this ▸ hlast_mem_S)
    -- The right edge `s(P₀[j], P₀[j + 1])` is unbroken, so lies in `listEdges q`!
    have heR_P₀ : s(P₀[j]'hj, P₀[j + 1]'hj_lt_last) ∈ listEdges P₀ :=
      mem_listEdges_iff.mpr ⟨j, hj_lt_last, rfl⟩
    have heR_q : s(q[k]'hk, P₀[j + 1]'hj_lt_last) ∈ listEdges q := by
      rw [hqk]
      exact hunbroken q hqR _ _ heR_P₀ hvNotS (hright hj_lt_last)
    by_cases hj0 : j = 0
    · -- `P₀[0] = q[0]`, so `k = 0`, and `q[0]` has only ONE incident edge in `q`, namely `s(q[0], q[1])`!
      have hk0 : k = 0 := by
        have h1 : q[0]'(by omega) = P₀[0]'(by omega) := by
          rw [← List.head_eq_getElem_zero hq_ne, ← List.head_eq_getElem_zero hP₀_ne]
          exact hqhd hq_ne
        have h2 : q[k]'hk = q[0]'(by omega) := by
          rw [hqk, h1]; congr 1
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hqnd)
          (a₁ := ⟨k, hk⟩) (a₂ := ⟨0, by omega⟩) h2)
      rcases listEdges_incident_to_getElem hqnd hk heR_q with ⟨hpos, _⟩ | ⟨_, hEq⟩
      · omega
      · exact hright hj_lt_last (hEq ▸ hqk1_S)
    · -- `0 < j`, so BOTH `s(P₀[j], P₀[j - 1])` and `s(P₀[j], P₀[j + 1])` lie in `listEdges q`!
      have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
      have heL_P₀ : s(P₀[j]'hj, P₀[j - 1]'(by omega)) ∈ listEdges P₀ := by
        rw [Sym2.eq_swap]
        refine mem_listEdges_iff.mpr ⟨j - 1, by omega, ?_⟩
        congr 2; omega
      have heL_q : s(q[k]'hk, P₀[j - 1]'(by omega)) ∈ listEdges q := by
        rw [hqk]
        exact hunbroken q hqR _ _ heL_P₀ hvNotS (hleft hj_pos)
      have hLR_ne : P₀[j - 1]'(by omega) ≠ P₀[j + 1]'hj_lt_last := by
        intro hEq
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP₀_nodup)
          (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j + 1, hj_lt_last⟩) hEq)
        dsimp at this; omega
      rcases listEdges_incident_to_getElem hqnd hk heR_q with ⟨_, hR_eq⟩ | ⟨_, hR_eq⟩
      · rcases listEdges_incident_to_getElem hqnd hk heL_q with ⟨_, hL_eq⟩ | ⟨_, hL_eq⟩
        · exact hLR_ne (hL_eq.trans hR_eq.symm)
        · exact hleft hj_pos (hL_eq ▸ hqk1_S)
      · exact hright hj_lt_last (hR_eq ▸ hqk1_S)
  -- Step 7: Count `U.card < 3 * S.card`.
  have hU_card : U.card < 3 * S.card := by
    let idxOf : V → ℕ := fun v => P₀.idxOf v
    let leftN : V → V := fun s =>
      if h : 0 < P₀.idxOf s ∧ P₀.idxOf s < P₀.length then P₀[P₀.idxOf s - 1]'(by omega) else s
    let rightN : V → V := fun s =>
      if h : P₀.idxOf s + 1 < P₀.length then P₀[P₀.idxOf s + 1]'h else s
    have hidx_get : ∀ (j : ℕ) (hj : j < P₀.length), P₀.idxOf (P₀[j]'hj) = j :=
      fun j hj => List.Nodup.idxOf_getElem hP₀_nodup j hj
    have hsub : N_S \ S ⊆ (S.image leftN) ∪ ((S.erase (P₀.getLast hP₀_ne)).image rightN) := by
      intro v hv
      rw [Finset.mem_union]
      rcases hNS_adj_P₀ v hv with ⟨j, hj, rfl, ⟨hpos, hL⟩ | ⟨hlt, hR⟩⟩
      · right
        refine Finset.mem_image.mpr ⟨P₀[j - 1]'(by omega), ?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨?_, hL⟩
          intro heq
          rw [List.getLast_eq_getElem hP₀_ne] at heq
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP₀_nodup)
            (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨P₀.length - 1, by omega⟩) heq)
          dsimp at this; omega
        · simp only [rightN, hidx_get (j - 1) (by omega)]
          rw [dif_pos (by omega)]
          congr 1; omega
      · left
        refine Finset.mem_image.mpr ⟨P₀[j + 1]'hlt, hR, ?_⟩
        simp only [leftN, hidx_get (j + 1) hlt]
        rw [dif_pos (by omega)]
        simp
    have hcard_sdiff : (N_S \ S).card ≤ 2 * S.card - 1 := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (S.image leftN) ((S.erase (P₀.getLast hP₀_ne)).image rightN)
      have h3 : (S.image leftN).card ≤ S.card := Finset.card_image_le
      have h4 : ((S.erase (P₀.getLast hP₀_ne)).image rightN).card ≤
          (S.erase (P₀.getLast hP₀_ne)).card := Finset.card_image_le
      have h5 : (S.erase (P₀.getLast hP₀_ne)).card = S.card - 1 :=
        Finset.card_erase_of_mem hlast_mem_S
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
      omega
    have hU_eq : U.card = S.card + (N_S \ S).card := by
      have : U = S ∪ (N_S \ S) := by simp [U]
      rw [this, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
    omega
  exact ⟨S, hS_ne, hS_deg2, hU_card, hsum_lt_one⟩

end WeightedPosa

section CorePeeling

open Classical in
/-- Core peeling helper: given a graph `H`, a vertex set `U`, and threshold `τ : ℝ`, iteratively
peeling vertices of internal degree `< τ` produces `V_core ⊆ U` with internal min-degree `≥ τ`
such that the number of edges of `H[U]` touching `U \ V_core` is strictly bounded by `τ * |U \ V_core|`
(when `U \ V_core` is nonempty, and `≤ τ * |U \ V_core|` always). -/
lemma core_peeling_aux {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (U : Finset V) (τ : ℝ) (_hτ : 0 ≤ τ) :
    ∃ V_core ⊆ U,
      (∀ v ∈ V_core, τ ≤ ((H.neighborFinset v ∩ V_core).card : ℝ)) ∧
      ((inducedSubgraph H (U : Set V) \ inducedSubgraph H (V_core : Set V)).edgeFinset.card : ℝ) ≤
        τ * ((U \ V_core).card : ℝ) := by
  -- Strong induction on `U.card`
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    by_cases hgood : ∀ v ∈ U, τ ≤ ((H.neighborFinset v ∩ U).card : ℝ)
    · refine ⟨U, Finset.Subset.refl _, hgood, ?_⟩
      simp
    · push Not at hgood
      obtain ⟨u, huU, hu_lt⟩ := hgood
      let U' := U.erase u
      have hU'card : U'.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem huU
      obtain ⟨Vc, hVc_sub, hVc_deg, hVc_edges⟩ := ih U'.card hU'card U' rfl
      have hVc_U : Vc ⊆ U := hVc_sub.trans (Finset.erase_subset u U)
      refine ⟨Vc, hVc_U, hVc_deg, ?_⟩
      -- Decompose edges of `H[U] \ H[Vc]` into edges of `H[U'] \ H[Vc]` plus edges incident to `u` in `U`.
      have hsub_edges :
          (inducedSubgraph H (U : Set V) \ inducedSubgraph H (Vc : Set V)).edgeFinset ⊆
          (inducedSubgraph H (U' : Set V) \ inducedSubgraph H (Vc : Set V)).edgeFinset ∪
          (H.neighborFinset u ∩ U).image (fun w => s(u, w)) := by
        intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeSet, sdiff_adj] at he
          rcases he with ⟨⟨haU, hbU, hab⟩, hnotVc⟩
          rw [Finset.mem_union]
          by_cases hau : a = u
          · subst hau; right
            exact Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr ⟨(mem_neighborFinset H a b).mpr hab, hbU⟩, rfl⟩
          · by_cases hbu : b = u
            · subst hbu; right
              exact Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr ⟨(mem_neighborFinset H b a).mpr hab.symm, haU⟩,
                Sym2.eq_swap⟩
            · left
              rw [mem_edgeFinset, mem_edgeSet, sdiff_adj]
              exact ⟨⟨Finset.mem_erase.mpr ⟨hau, haU⟩, Finset.mem_erase.mpr ⟨hbu, hbU⟩, hab⟩, hnotVc⟩
      have hcard_le :
          (inducedSubgraph H (U : Set V) \ inducedSubgraph H (Vc : Set V)).edgeFinset.card ≤
          (inducedSubgraph H (U' : Set V) \ inducedSubgraph H (Vc : Set V)).edgeFinset.card +
          (H.neighborFinset u ∩ U).card := by
        calc _ ≤ ((inducedSubgraph H (U' : Set V) \ inducedSubgraph H (Vc : Set V)).edgeFinset ∪
                (H.neighborFinset u ∩ U).image (fun w => s(u, w))).card := Finset.card_le_card hsub_edges
          _ ≤ _ + ((H.neighborFinset u ∩ U).image (fun w => s(u, w))).card := Finset.card_union_le _ _
          _ ≤ _ + (H.neighborFinset u ∩ U).card := Nat.add_le_add_left Finset.card_image_le _
      have hsdiff_card : (U \ Vc).card = (U' \ Vc).card + 1 := by
        have hu_not_Vc : u ∉ Vc := fun h => (Finset.notMem_erase u U) (hVc_sub h)
        have hEq : U \ Vc = insert u (U' \ Vc) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, U', Finset.mem_erase]
          constructor
          · intro ⟨hxU, hxVc⟩
            by_cases hxu : x = u
            · left; exact hxu
            · right; exact ⟨⟨hxu, hxU⟩, hxVc⟩
          · rintro (rfl | ⟨⟨_, hxU⟩, hxVc⟩)
            · exact ⟨huU, hu_not_Vc⟩
            · exact ⟨hxU, hxVc⟩
        rw [hEq, Finset.card_insert_of_notMem (by simp [U'])]
      have hcardR : ((inducedSubgraph H (U : Set V) \ inducedSubgraph H (Vc : Set V)).edgeFinset.card : ℝ) ≤
          ((inducedSubgraph H (U' : Set V) \ inducedSubgraph H (Vc : Set V)).edgeFinset.card : ℝ) +
          ((H.neighborFinset u ∩ U).card : ℝ) := by exact_mod_cast hcard_le
      have hsdiffR : ((U \ Vc).card : ℝ) = ((U' \ Vc).card : ℝ) + 1 := by exact_mod_cast hsdiff_card
      rw [hsdiffR]
      linarith

open Classical in
/-- **Weighted Pósa + Markov + Core Peeling**:
Given `G` with `G.edgeSet.Nonempty`, `∀ v, G.degree v = 0 ∨ 2 ≤ G.degree v`, and no simple cycle
of `vertWeight`-sum `≥ 1`, produces `S' ⊆ U`, `V_core ⊆ U` (`W = U \ V_core`), and the subgraph `H`
of edges of `G` incident to `S'` with:
- `m = U.card > 0`, `S'.Nonempty`, `V_core.Nonempty`
- `∀ v ∈ S', ∀ w, G.Adj v w → w ∈ U`
- `∀ v ∈ S', 2 ≤ G.degree v`
- `(U.card : ℝ) < 6 * (S'.card : ℝ)`
- `((U.card : ℝ) / 7) < ((S' ∩ V_core).card : ℝ)`
- `H ≤ inducedSubgraph G U` and `∀ v ∈ S', ∀ w, G.Adj v w → H.Adj v w`
- `∀ v ∈ V_core, (1 / (log2 (U.card + 2))^2) * U.card ≤ ((H.neighborFinset v ∩ V_core).card : ℝ)`. -/
theorem weighted_posa_core_peeling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hneE : G.edgeSet.Nonempty)
    (hmin : ∀ v : V, G.degree v = 0 ∨ 2 ≤ G.degree v)
    (hnocyc : ∀ l : List V, (hl : l ≠ []) → l.Nodup → l.IsChain G.Adj → 3 ≤ l.length →
      G.Adj (l.getLast hl) (l.head hl) → ∑ v ∈ l.toFinset, vertWeight (G.degree v) < 1) :
    ∃ (S' U V_core : Finset V) (H : SimpleGraph V),
      S'.Nonempty ∧ S' ⊆ U ∧ V_core ⊆ U ∧ V_core.Nonempty ∧
      (∀ v ∈ S', ∀ w, G.Adj v w → w ∈ U) ∧
      (∀ v ∈ S', 2 ≤ G.degree v) ∧
      (U.card : ℝ) < 6 * (S'.card : ℝ) ∧
      (U.card : ℝ) / 7 < ((S' ∩ V_core).card : ℝ) ∧
      H ≤ inducedSubgraph G (U : Set V) ∧
      (∀ u v, H.Adj u v ↔ G.Adj u v ∧ (u ∈ S' ∨ v ∈ S')) ∧
      (∀ v ∈ V_core,
        (1 / (log2 ((U.card : ℝ) + 2)) ^ 2) * (U.card : ℝ) ≤
          ((H.neighborFinset v ∩ V_core).card : ℝ)) := by
  -- Define strictly positive vertex weight `w v := if G.degree v = 0 then 1 else vertWeight (G.degree v)`.
  let w : V → ℝ := fun v => if G.degree v = 0 then 1 else vertWeight (G.degree v)
  have hw_pos : ∀ v : V, 0 < w v := by
    intro v
    simp only [w]
    split_ifs with h0
    · norm_num
    · unfold vertWeight
      have hd_pos : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hlog_pos : 0 < log2 ((G.degree v : ℝ) + 2) := log2_pos (by linarith)
      positivity
  have hnocyc_w : ∀ l : List V, (hl : l ≠ []) → l.Nodup → l.IsChain G.Adj → 3 ≤ l.length →
      G.Adj (l.getLast hl) (l.head hl) → ∑ v ∈ l.toFinset, w v < 1 := by
    intro l hl hn hc hlen hclose
    have hsum_eq : ∑ v ∈ l.toFinset, w v = ∑ v ∈ l.toFinset, vertWeight (G.degree v) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv_l : v ∈ l := List.mem_toFinset.mp hv
      have hdeg_pos : G.degree v ≠ 0 := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv_l
        rw [SimpleGraph.degree, ← Nat.pos_iff_ne_zero]
        by_cases hlt : i + 1 < l.length
        · exact Finset.card_pos.mpr ⟨l[i + 1], (mem_neighborFinset G _ _).mpr
            (List.isChain_iff_getElem.mp hc i hlt)⟩
        · have hpos : 0 < i := by omega
          have hadj := List.isChain_iff_getElem.mp hc (i - 1) (by omega)
          have heq : l[i - 1 + 1]'(by omega) = l[i]'hi := by congr 1; omega
          rw [heq] at hadj
          exact Finset.card_pos.mpr ⟨l[i - 1], (mem_neighborFinset G _ _).mpr hadj.symm⟩
      simp [w, hdeg_pos]
    rw [hsum_eq]
    exact hnocyc l hl hn hc hlen hclose
  obtain ⟨S, hSne, hSdeg2, hUcard, hsumU⟩ := weighted_posa G hneE hmin w hw_pos hnocyc_w
  let N_S := Finset.univ.filter (fun u => ∃ v ∈ S, G.Adj v u)
  let U := S ∪ N_S
  change U.card < 3 * S.card at hUcard
  change ∑ v ∈ U, w v < 1 at hsumU
  -- Markov filter `S' = {v ∈ S : w v ≤ 2 / |S|}`.
  let S' := S.filter (fun v => w v ≤ 2 / (S.card : ℝ))
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSne
  have hS_sub_U : S ⊆ U := Finset.subset_union_left
  have hS'_sub_S : S' ⊆ S := Finset.filter_subset _ _
  have hS'_sub_U : S' ⊆ U := hS'_sub_S.trans hS_sub_U
  have hS'_card : (S.card : ℝ) / 2 < (S'.card : ℝ) := by
    let Bad := S \ S'
    have hBad_sum : (Bad.card : ℝ) * (2 / (S.card : ℝ)) ≤ ∑ v ∈ Bad, w v := by
      calc (Bad.card : ℝ) * (2 / (S.card : ℝ))
          = ∑ _v ∈ Bad, (2 / (S.card : ℝ)) := by simp
        _ ≤ ∑ v ∈ Bad, w v := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [Finset.mem_sdiff] at hv
            have : ¬ w v ≤ 2 / (S.card : ℝ) := fun h =>
              hv.2 (Finset.mem_filter.mpr ⟨hv.1, h⟩)
            linarith
    have hBad_lt : ∑ v ∈ Bad, w v < 1 := by
      calc ∑ v ∈ Bad, w v
          ≤ ∑ v ∈ U, w v := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.sdiff_subset.trans hS_sub_U) (fun v _ _ => le_of_lt (hw_pos v))
        _ < 1 := hsumU
    have hBad_card_lt : (Bad.card : ℝ) < (S.card : ℝ) / 2 := by
      have : (Bad.card : ℝ) * (2 / (S.card : ℝ)) < 1 := lt_of_le_of_lt hBad_sum hBad_lt
      have hmul := mul_lt_mul_of_pos_right this hSpos
      have hsimp : (Bad.card : ℝ) * (2 / (S.card : ℝ)) * (S.card : ℝ) = 2 * (Bad.card : ℝ) := by
        field_simp
      rw [hsimp] at hmul
      linarith
    have hsplit : S.card = S'.card + Bad.card := by
      have := Finset.card_sdiff_add_card_eq_card hS'_sub_S
      dsimp only [Bad]
      omega
    have hsplitR : (S.card : ℝ) = (S'.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hsplit
    linarith
  have hS'ne : S'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    rw [heq, Finset.card_empty, Nat.cast_zero] at hS'_card
    linarith
  have hU_lt_6S' : (U.card : ℝ) < 6 * (S'.card : ℝ) := by
    have hUcardR : (U.card : ℝ) < 3 * (S.card : ℝ) := by exact_mod_cast hUcard
    linarith
  have hNsub : ∀ v ∈ S', ∀ u, G.Adj v u → u ∈ U := by
    intro v hv u hvu
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hS'_sub_S hv, hvu⟩)
  have hS'deg2 : ∀ v ∈ S', 2 ≤ G.degree v := fun v hv => hSdeg2 v (hS'_sub_S hv)
  -- Degree lower bound on `S'`: `deg_G(v) ≥ 100 * m / log2(m + 2)^2`.
  let m : ℝ := (U.card : ℝ)
  let c' : ℝ := 1 / (log2 (m + 2)) ^ 2
  have hm_pos : 0 < m := by
    have : 0 < U.card := Finset.card_pos.mpr ⟨hS'ne.choose, hS'_sub_U hS'ne.choose_spec⟩
    dsimp only [m]
    exact_mod_cast this
  have hlogm_pos : 0 < log2 (m + 2) := log2_pos (by linarith)
  have hc'_pos : 0 < c' := by positivity
  have hS'_deg_lb : ∀ v ∈ S', 100 * c' * m ≤ (G.degree v : ℝ) := by
    intro v hv
    have hv_deg2 := hS'deg2 v hv
    have hv_pos : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast (show 0 < G.degree v by omega)
    have hwv : vertWeight (G.degree v) ≤ 2 / (S.card : ℝ) := by
      have h1 := (Finset.mem_filter.mp hv).2
      have hne0 : G.degree v ≠ 0 := by omega
      simpa [w, hne0] using h1
    have hdeg_le_m : (G.degree v : ℝ) ≤ m := by
      have hsub : G.neighborFinset v ⊆ U := fun u hu => hNsub v hv u ((mem_neighborFinset G v u).mp hu)
      have := Finset.card_le_card hsub
      dsimp only [m]
      rw [SimpleGraph.degree]
      exact_mod_cast this
    have hlog_le : log2 ((G.degree v : ℝ) + 2) ≤ log2 (m + 2) :=
      log2_le_log2 (by linarith) (by linarith)
    have hlog_v_pos : 0 < log2 ((G.degree v : ℝ) + 2) := log2_pos (by linarith)
    have hlog_sq_le : (log2 ((G.degree v : ℝ) + 2)) ^ 2 ≤ (log2 (m + 2)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlog_v_pos) hlog_le 2
    have hU3S : m < 3 * (S.card : ℝ) := by
      dsimp only [m]
      exact_mod_cast hUcard
    have h2S_lt : 2 / (S.card : ℝ) < 6 / m := by
      rw [div_lt_div_iff₀ hSpos hm_pos]
      linarith
    have hwt_lt : 600 / ((G.degree v : ℝ) * (log2 (m + 2)) ^ 2) < 6 / m := by
      calc 600 / ((G.degree v : ℝ) * (log2 (m + 2)) ^ 2)
          ≤ 600 / ((G.degree v : ℝ) * (log2 ((G.degree v : ℝ) + 2)) ^ 2) := by
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            exact mul_le_mul_of_nonneg_left hlog_sq_le (le_of_lt hv_pos)
        _ = vertWeight (G.degree v) := rfl
        _ ≤ 2 / (S.card : ℝ) := hwv
        _ < 6 / m := h2S_lt
    rw [div_lt_div_iff₀ (by positivity) hm_pos] at hwt_lt
    have h100 : 100 * m ≤ (G.degree v : ℝ) * (log2 (m + 2)) ^ 2 := by linarith
    have hc'm_eq : 100 * c' * m = (100 * m) / (log2 (m + 2)) ^ 2 := by unfold c'; ring
    rw [hc'm_eq, div_le_iff₀ (by positivity)]
    exact h100
  -- Define `H` = edges of `G` with at least one endpoint in `S'`.
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ (u ∈ S' ∨ v ∈ S')
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless.irrefl := fun _ h => G.loopless.irrefl _ h.1 }
  have hH_le_ind : H ≤ inducedSubgraph G (U : Set V) := by
    intro u v ⟨huv, hmem⟩
    rcases hmem with hu | hv
    · exact ⟨hS'_sub_U hu, hNsub u hu v huv, huv⟩
    · exact ⟨hNsub v hv u huv.symm, hS'_sub_U hv, huv⟩
  -- Core peeling on `H` inside `U` at threshold `τ = c' * m`.
  obtain ⟨V_core, hVc_sub, hVc_deg, hVc_edges⟩ :=
    core_peeling_aux H U (c' * m) (by positivity)
  -- Show `(S' ∩ V_core).card > m / 7`.
  have hS'Vc_gt : m / 7 < ((S' ∩ V_core).card : ℝ) := by
    let W := U \ V_core
    let SW := S' ∩ W
    -- Every `v ∈ SW` has `deg_H(v) = deg_G(v) ≥ 100 * c' * m`, and every incident edge of `v` in `H`
    -- lies in `H[U] \ H[V_core]`.
    have hdeg_H_eq : ∀ v ∈ S', (H.neighborFinset v ∩ U).card = G.degree v := by
      intro v hv
      rw [SimpleGraph.degree]
      congr 1; ext u
      simp only [Finset.mem_inter, mem_neighborFinset]
      constructor
      · intro ⟨h1, _⟩; exact h1.1
      · intro h1; exact ⟨⟨h1, Or.inl hv⟩, hNsub v hv u h1⟩
    -- Handshaking on `H[U] \ H[V_core]`: `∑ v ∈ SW, deg_G(v) ≤ 2 * |E(H[U] \ H[V_core])|`.
    have hsum_SW_le : ∑ v ∈ SW, G.degree v ≤
        2 * (inducedSubgraph H (U : Set V) \ inducedSubgraph H (V_core : Set V)).edgeFinset.card := by
      let Dgraph := inducedSubgraph H (U : Set V) \ inducedSubgraph H (V_core : Set V)
      have hdeg_le : ∀ v ∈ SW, G.degree v ≤ Dgraph.degree v := by
        intro v hv
        have hvS' : v ∈ S' := (Finset.mem_inter.mp hv).1
        have hvW : v ∈ W := (Finset.mem_inter.mp hv).2
        have hvNotVc : v ∉ V_core := (Finset.mem_sdiff.mp hvW).2
        rw [← hdeg_H_eq v hvS', SimpleGraph.degree]
        refine Finset.card_le_card fun u hu => ?_
        rw [Finset.mem_inter, mem_neighborFinset] at hu
        rw [mem_neighborFinset]
        exact ⟨⟨hS'_sub_U hvS', hu.2, hu.1⟩, fun h => hvNotVc h.1⟩
      calc ∑ v ∈ SW, G.degree v
          ≤ ∑ v ∈ SW, Dgraph.degree v := Finset.sum_le_sum hdeg_le
        _ ≤ ∑ v : V, Dgraph.degree v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = 2 * (inducedSubgraph H (U : Set V) \ inducedSubgraph H (V_core : Set V)).edgeFinset.card := by
            convert SimpleGraph.sum_degrees_eq_twice_card_edges Dgraph
    have hSW_lb : (SW.card : ℝ) * (100 * c' * m) ≤ ∑ v ∈ SW, (G.degree v : ℝ) := by
      calc (SW.card : ℝ) * (100 * c' * m)
          = ∑ _v ∈ SW, (100 * c' * m) := by simp
        _ ≤ ∑ v ∈ SW, (G.degree v : ℝ) :=
            Finset.sum_le_sum fun v hv => hS'_deg_lb v (Finset.mem_inter.mp hv).1
    have hW_le_m : (W.card : ℝ) ≤ m := by
      dsimp only [W, m]
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : U \ V_core ⊆ U)
    have hSW_ub : (SW.card : ℝ) * (100 * c' * m) ≤ 2 * (c' * m) * m := by
      have hsumR : (∑ v ∈ SW, (G.degree v : ℝ)) ≤
          2 * ((inducedSubgraph H (U : Set V) \ inducedSubgraph H (V_core : Set V)).edgeFinset.card : ℝ) := by
        exact_mod_cast hsum_SW_le
      have h2 : 2 * ((inducedSubgraph H (U : Set V) \ inducedSubgraph H (V_core : Set V)).edgeFinset.card : ℝ) ≤
          2 * ((c' * m) * (W.card : ℝ)) := mul_le_mul_of_nonneg_left hVc_edges (by norm_num)
      have h3 : 2 * ((c' * m) * (W.card : ℝ)) ≤ 2 * (c' * m) * m := by
        nlinarith [mul_pos hc'_pos hm_pos]
      linarith
    have hSW_card_le : (SW.card : ℝ) ≤ m / 50 := by
      have hcm_pos : 0 < c' * m := mul_pos hc'_pos hm_pos
      nlinarith
    have hS'_split : S'.card = (S' ∩ V_core).card + SW.card := by
      have hdisj : Disjoint (S' ∩ V_core) SW := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
      have hunion : (S' ∩ V_core) ∪ SW = S' := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, SW, W, Finset.mem_sdiff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hx
          by_cases hvc : x ∈ V_core
          · exact Or.inl ⟨hx, hvc⟩
          · exact Or.inr ⟨hx, hS'_sub_U hx, hvc⟩
      calc S'.card = ((S' ∩ V_core) ∪ SW).card := by rw [hunion]
        _ = (S' ∩ V_core).card + SW.card := Finset.card_union_of_disjoint hdisj
    have hS'_splitR : (S'.card : ℝ) = ((S' ∩ V_core).card : ℝ) + (SW.card : ℝ) := by
      exact_mod_cast hS'_split
    linarith
  have hVc_ne : V_core.Nonempty := by
    have hpos : 0 < (S' ∩ V_core).card := by
      by_contra h
      have h0 : (S' ∩ V_core).card = 0 := by omega
      rw [h0, Nat.cast_zero] at hS'Vc_gt
      linarith
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, (Finset.mem_inter.mp hv).2⟩
  refine ⟨S', U, V_core, H, hS'ne, hS'_sub_U, hVc_sub, hVc_ne, hNsub, hS'deg2,
    hU_lt_6S', hS'Vc_gt, hH_le_ind, fun _ _ => Iff.rfl, hVc_deg⟩

end CorePeeling

end Erdos184
