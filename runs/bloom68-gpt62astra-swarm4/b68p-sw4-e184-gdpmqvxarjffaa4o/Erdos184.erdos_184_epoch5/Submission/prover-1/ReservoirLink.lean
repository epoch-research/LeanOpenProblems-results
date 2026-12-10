import Submission.ReservoirTypes

/-!
# Fresh connectors from a router pool

Remove heavily loaded vertices before choosing the auxiliary path. Each of its hops
then has a two-edge lift through the reserve, avoiding the forbidden edges. Midpoints
need not be distinct: cycle erasure gives a short path without introducing any new
edges or vertices.
-/

open SimpleGraph

namespace Erdos184.Highmin

variable {V : Type*} [Fintype V]

/-- Count vertex-edge incidences by edges; diagonal pairs contribute only once. -/
private theorem sum_edgeLoad_le (E : Finset (Sym2 V)) :
    ∑ v, edgeLoad E v ≤ 2 * E.card := by
  classical
  let inc := fun (v : V) (e : Sym2 V) => v ∈ e
  have htwo (e : Sym2 V) : (Finset.bipartiteBelow inc Finset.univ e).card ≤ 2 := by
    induction e using Sym2.ind with
    | _ a b =>
      have h : Finset.bipartiteBelow inc Finset.univ s(a, b) = {a, b} := by
        ext v
        simp [inc]
      rw [h]
      exact Finset.card_le_two
  calc
    ∑ v, edgeLoad E v = ∑ e ∈ E, (Finset.bipartiteBelow inc Finset.univ e).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow inc
    _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum fun e _ => htwo e
    _ = 2 * E.card := by simp [Nat.mul_comm]

private theorem load_bound (E : Finset (Sym2 V)) {m : ℕ} (H : Finset V)
    (hH : ∀ v ∈ H, m ≤ edgeLoad E v) : H.card * m ≤ 2 * E.card := calc
  H.card * m = ∑ _v ∈ H, m := by simp
  _ ≤ ∑ v ∈ H, edgeLoad E v := Finset.sum_le_sum hH
  _ ≤ ∑ v, edgeLoad E v := Finset.sum_le_sum_of_subset (Finset.subset_univ H)
  _ ≤ 2 * E.card := sum_edgeLoad_le E

private theorem small_list_bound {k b r : ℕ} (hk : 0 < k) (hb : b ≤ 2 * k ^ 9 + 2)
    (hr : 9 ≤ r) : b ≤ 4 * k ^ r := by
  have := Nat.pow_le_pow_right hk hr
  have := pow_pos hk r
  omega

private theorem aux_budget {k n e h b : ℕ} (hk : 10 ^ 7 ≤ k) (hn : n ≤ 2 * k ^ 1000)
    (he : e ≤ 128 * n * k ^ 9) (hh : h * k ^ 80 ≤ 2 * e) (hb : b ≤ 2 * k ^ 9 + 2) :
    h + b < k ^ 930 := by
  have hk0 : 0 < k := by omega
  have hh' : h ≤ 512 * k ^ 929 := by
    apply Nat.le_of_mul_le_mul_right (c := k ^ 80) _ (pow_pos hk0 _)
    calc
      h * k ^ 80 ≤ 2 * e := hh
      _ ≤ 2 * (128 * (2 * k ^ 1000) * k ^ 9) :=
        Nat.mul_le_mul_left 2 (he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 128 hn)))
      _ = (512 * k ^ 929) * k ^ 80 := by ring
  have hb' : b ≤ 4 * k ^ 929 := small_list_bound hk0 hb (by decide)
  calc
    h + b ≤ 516 * k ^ 929 := by omega
    _ < k * k ^ 929 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hk0 _)
    _ = k ^ 930 := by rw [show 930 = 929 + 1 by decide, pow_succ' k 929]

private theorem midpoint_budget {k b : ℕ} (hk : 10 ^ 7 ≤ k) (hb : b ≤ 2 * k ^ 9 + 2) :
    b + 2 * k ^ 80 < k ^ 85 := by
  have hk0 : 0 < k := by omega
  have hb' : b ≤ 4 * k ^ 80 := small_list_bound hk0 hb (by decide)
  calc
    b + 2 * k ^ 80 ≤ 6 * k ^ 80 := by omega
    _ < k * k ^ 80 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hk0 _)
    _ = k ^ 81 := (pow_succ' k 80).symm
    _ ≤ k ^ 85 := Nat.pow_le_pow_right hk0 (by decide)

variable {G J : SimpleGraph V} {Cs : Finset (Finset V)} {U : Finset V} {k : ℕ}

/-- An endpoint rules out at most its load in potential midpoints: the map sending
`z` to the unordered pair `s(u,z)` is injective for fixed `u`. -/
private theorem fresh_midpoint (pool : RouterPool G J Cs U k) {E : Finset (Sym2 V)}
    {B : Finset V} (hbudget : B.card + 2 * k ^ 80 < k ^ 85)
    {u w : V} (huw : J.Adj u w) (hu : edgeLoad E u < k ^ 80) (hw : edgeLoad E w < k ^ 80) :
    ∃ z, z ∈ U ∧ z ∉ B ∧ G.Adj u z ∧ G.Adj z w ∧ s(u, z) ∉ E ∧ s(z, w) ∉ E := by
  classical
  let D (t : V) := Finset.univ.filter fun z : V => s(t, z) ∈ E
  have hD (t : V) : (D t).card ≤ edgeLoad E t := by
    apply Finset.card_le_card_of_injOn (Sym2.mkEmbedding t)
    · intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2, Sym2.mem_mk_left _ _⟩
    · exact (Sym2.mkEmbedding t).injective.injOn
  have hbad : (B ∪ (D u ∪ D w)).card < k ^ 85 := calc
    _ ≤ B.card + ((D u).card + (D w).card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ B.card + 2 * k ^ 80 := by
      rw [two_mul]
      exact Nat.add_le_add_left (Nat.add_le_add ((hD u).trans hu.le) ((hD w).trans hw.le)) _
    _ < k ^ 85 := hbudget
  obtain ⟨z, hz, hnot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (hbad.trans_le (pool.hop u w huw))
  simp only [Finset.mem_inter, G.mem_neighborFinset] at hz
  simp only [Finset.mem_union, not_or, D, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
  exact ⟨z, hz.2, hnot.1, hz.1.1, hz.1.2.symm, hnot.2.1, Sym2.eq_swap ▸ hnot.2.2⟩

/-- Lift each hop independently. The new walk need not be a path: a midpoint may
have occurred earlier. The predicate `allowed` controls its entire support. -/
private theorem lift_aux_walk (pool : RouterPool G J Cs U k) {E : Finset (Sym2 V)}
    {B : Finset V} (hbudget : B.card + 2 * k ^ 80 < k ^ 85) {allowed : V → Prop}
    (hmid : ∀ z ∈ U, z ∉ B → allowed z) {u v : V} (p : J.Walk u v)
    (hp : ∀ z ∈ p.support, edgeLoad E z < k ^ 80 ∧ allowed z) :
    ∃ q : G.Walk u v, q.length = 2 * p.length ∧
      (∀ z ∈ q.support, allowed z) ∧ ∀ e ∈ q.edges, e ∉ E ∧ ∃ z ∈ U, z ∈ e := by
  induction p with
  | nil => exact ⟨.nil, by simp, fun z hz => (hp z hz).2, by simp⟩
  | @cons u w v huw p ih =>
    have hu := hp u (Walk.cons huw p).start_mem_support
    have htail (z : V) (hz : z ∈ p.support) := hp z (p.support_subset_support_cons huw hz)
    obtain ⟨z, hzU, hzB, huz, hzw, heuz, hezw⟩ :=
      fresh_midpoint pool hbudget huw hu.1 (htail w p.start_mem_support).1
    obtain ⟨q, hql, hqs, hqe⟩ := ih htail
    refine ⟨.cons huz (.cons hzw q), ?_, ?_, ?_⟩
    · simp only [Walk.length_cons]; omega
    · intro t ht
      simp only [Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · exact hu.2
      · exact hmid _ hzU hzB
      · exact hqs _ ht
    · intro e he
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨heuz, z, hzU, Sym2.mem_mk_right ..⟩
      · exact ⟨hezw, z, hzU, Sym2.mem_mk_left ..⟩
      · exact hqe _ he

/-- A router pool yields short paths in `G` avoiding the previously used edges
and the forbidden internal vertices. Neither endpoint has to avoid `B`. -/
theorem RouterPool.fresh (pool : RouterPool G J Cs U k) (hk : 10 ^ 7 ≤ k)
    (hN : Fintype.card V ≤ 2 * k ^ 1000) : FreshOracle G Cs U k := by
  classical
  intro C hC x y hx hy hxU hyU E B hE hB hxLoad hyLoad
  let H := Finset.univ.filter (fun v : V => k ^ 80 ≤ edgeLoad E v)
  have hH : H.card * k ^ 80 ≤ 2 * E.card :=
    load_bound E H fun _ hv => (Finset.mem_filter.mp hv).2
  have hW : (H ∪ B).card < k ^ 930 :=
    (Finset.card_union_le _ _).trans_lt (aux_budget hk hN hE hH hB)
  obtain ⟨p, _, hpl, hps⟩ := pool.aux C hC x hx y hy hxU hyU (H ∪ B) hW
  let allowed (z : V) := z = x ∨ z = y ∨ (z ∈ U ∧ z ∉ B)
  have hs (z : V) (hz : z ∈ p.support) : edgeLoad E z < k ^ 80 ∧ allowed z := by
    rcases hps z hz with rfl | rfl | hz'
    · exact ⟨hxLoad, Or.inl rfl⟩
    · exact ⟨hyLoad, Or.inr (Or.inl rfl)⟩
    · obtain ⟨hzU, hn⟩ := Finset.mem_sdiff.mp hz'
      simp only [Finset.mem_union, not_or] at hn
      exact ⟨by simpa [H] using hn.1, Or.inr (Or.inr ⟨hzU, hn.2⟩)⟩
  obtain ⟨q, hql, hqs, hqe⟩ := lift_aux_walk pool (midpoint_budget hk hB) (allowed := allowed)
    (fun _ hzU hzB => Or.inr (Or.inr ⟨hzU, hzB⟩)) p hs
  -- Erasing cycles only deletes vertices and edges of the lifted walk.
  have hpath (z : V) (hz : z ∈ q.toPath.val.support) : allowed z :=
    hqs z (q.support_toPath_subset_support hz)
  let link : Link G U x y := {
    walk := q.toPath.val
    path := q.toPath.property
    body := by
      intro z hz
      rcases hpath z hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.1)
    touch := fun e he => (hqe e (q.edges_toPath_subset_edges he)).2 }
  refine ⟨link, ?_, Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
  · exact q.length_bypass_le_length.trans (hql.le.trans (Nat.mul_le_mul_left 2 hpl))
  · intro e he
    exact (hqe e (q.edges_toPath_subset_edges (List.mem_toFinset.mp he))).1
  · intro z hz
    change z ∈ q.toPath.val.support.toFinset \ {x, y} at hz
    simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hpath z hz.1 with h | h | h
    · exact (hz.2 (Or.inl h)).elim
    · exact (hz.2 (Or.inr h)).elim
    · exact h.2

end Erdos184.Highmin
