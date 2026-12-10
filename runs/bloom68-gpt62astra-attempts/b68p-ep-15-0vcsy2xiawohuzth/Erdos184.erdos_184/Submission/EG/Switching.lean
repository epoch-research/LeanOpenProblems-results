import Submission.EG.Interface
import Submission.EG.HubLevels
import Submission.EG.HubSample

/-! # Greedy routing in a private switching set

Route one request at a time, keeping the union of the supplies. Each supply
costs at most the path length in edges and at most one edge at either port.
Thus the *request* load, not the number of paths times their lengths, controls
the used degrees outside the hub.
-/

namespace Research184
open SimpleGraph Finset Filter
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

/-- The part of `CanSwitch` required of a single request's supply. -/
private def Serves (G : SimpleGraph V) (U : Finset V) (x y : V) (K : SimpleGraph V) : Prop :=
  K ≤ G ∧ K.Reachable x y ∧ ∀ a b, K.Adj a b → (a ∈ U ∨ b ∈ U) ∧
    a ∈ insert x (insert y U) ∧ b ∈ insert x (insert y U)

private structure Fresh (G used : SimpleGraph V) (U : Finset V) (x y : V) (len : ℕ)
    (K : SimpleGraph V) : Prop where
  serves : Serves G U x y K
  disjoint : Disjoint K used
  size : K.edgeFinset.card ≤ len
  load : ∀ v ∉ U, K.degree v ≤ if x = v ∨ y = v then 1 else 0

private theorem fresh_bot (G used : SimpleGraph V) (U : Finset V) (x : V) (len : ℕ) :
    Fresh G used U x x len ⊥ := by
  refine ⟨⟨bot_le, .refl _, fun _ _ h => h.elim⟩, disjoint_bot_left, ?_, ?_⟩
  · simp [edgeFinset, edgeSet_bot]
  · intro v _
    simp only [degree, neighborFinset_bot, card_empty, Nat.zero_le]

/-- A simple path of length at least two has no edge between its ports.
Its spanning graph uses exactly one edge at either end and no edge at any
other vertex outside `U`. -/
private theorem fresh_of_path {G used : SimpleGraph V} {U : Finset V} {x y : V} {len : ℕ}
    {p : (G \ used).Walk x y} (hp : p.IsPath) (hl : p.length ≤ len)
    (hs : ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ U) (h₂ : 2 ≤ p.length) :
    Fresh G used U x y len p.toSubgraph.spanningCoe := by
  classical
  let K := p.toSubgraph.spanningCoe
  have hxy : ¬ K.Adj x y := by
    intro h
    have := (hp.getVert_eq_end_iff (i := 1) (by omega)).mp (hp.snd_of_toSubgraph_adj h)
    omega
  have support {a b} (h : K.Adj a b) : a = x ∨ a = y ∨ a ∈ U :=
    hs a (Walk.mem_support_of_adj_toSubgraph h)
  have inside {a b} (h : K.Adj a b) : a ∈ insert x (insert y U) := by
    simpa only [mem_insert] using support h
  have port {a b} (h : K.Adj a b) (ha : a ∉ U) : a = x ∨ a = y :=
    (or_assoc.mpr (support h)).resolve_right ha
  have hub {a b} (h : K.Adj a b) : a ∈ U ∨ b ∈ U := by
    by_contra! hn
    have ha := port h hn.1
    have hb := port h.symm hn.2
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact K.irrefl h
    · exact hxy h
    · exact hxy h.symm
    · exact K.irrefl h
  have hle : K ≤ G \ used := p.toSubgraph.spanningCoe_le
  refine ⟨⟨hle.trans sdiff_le, ⟨p.transfer K (fun _ h => p.mem_edges_toSubgraph.mpr h)⟩,
    fun _ _ h => ⟨hub h, inside h, inside h.symm⟩⟩, disjoint_sdiff_self_left.mono_left hle, ?_, ?_⟩
  · have he : K.edgeFinset = p.edges.toFinset := by
      ext e
      exact (mem_edgeFinset.trans p.mem_edges_toSubgraph).trans List.mem_toFinset.symm
    change K.edgeFinset.card ≤ len
    rw [he]
    exact p.edges.toFinset_card_le.trans (p.length_edges.trans_le hl)
  · have hn : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have one {v w : V} (h : p.toSubgraph.neighborSet v = {w}) : K.degree v = 1 := by
      have hN : K.neighborFinset v = {w} := by
        ext z
        rw [mem_neighborFinset]
        change z ∈ p.toSubgraph.neighborSet v ↔ _
        simp [h]
      simp only [degree, hN, card_singleton]
    intro v hv
    split_ifs with h
    · rcases h with rfl | rfl
      · exact (one (hp.neighborSet_toSubgraph_startpoint hn)).le
      · exact (one (hp.neighborSet_toSubgraph_endpoint hn)).le
    · have hiso : K.IsIsolated v := fun _ hvw => h ((port hvw hv).imp Eq.symm Eq.symm)
      exact hiso.degree_eq_zero.le

/-- State of the greedy algorithm on a subset of the request indices. The
last field counts processed requests incident to each port, counting an index
at most once just as in `CanSwitch`. -/
private structure Packing (G : SimpleGraph V) (U : Finset V) {m : ℕ} (x y : Fin m → V)
    (len : ℕ) (s : Finset (Fin m)) where
  L : Fin m → SimpleGraph V
  used : SimpleGraph V
  routed : ∀ i ∈ s, Serves G U (x i) (y i) (L i) ∧ L i ≤ used
  disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (L i) (L j)
  size : used.edgeFinset.card ≤ s.card * len
  load : ∀ v ∉ U, used.degree v ≤ (s.filter fun i => x i = v ∨ y i = v).card

private theorem pack_empty (G : SimpleGraph V) (U : Finset V) {m : ℕ} (x y : Fin m → V)
    (len : ℕ) : Nonempty (Packing G U x y len ∅) := by
  refine ⟨⟨fun _ => ⊥, ⊥, ?_, ?_, ?_, ?_⟩⟩ <;> simp

private theorem pack_insert {G : SimpleGraph V} {U : Finset V} {m : ℕ} {x y : Fin m → V}
    {len : ℕ} {s : Finset (Fin m)} (P : Packing G U x y len s) {i : Fin m} (hi : i ∉ s)
    {K : SimpleGraph V} (hK : Fresh G P.used U (x i) (y i) len K) :
    Nonempty (Packing G U x y len (insert i s)) := by
  classical
  let L (j : Fin m) := if j = i then K else P.L j
  refine ⟨⟨L, P.used ⊔ K, ?_, ?_, ?_, ?_⟩⟩
  · intro j hj
    by_cases hji : j = i
    · subst j
      simpa only [L, if_pos rfl] using And.intro hK.serves (le_sup_right : K ≤ P.used ⊔ K)
    · obtain ⟨hs, hu⟩ := P.routed j ((mem_insert.mp hj).resolve_left hji)
      simpa only [L, if_neg hji] using And.intro hs (hu.trans (le_sup_left : P.used ≤ P.used ⊔ K))
  · intro a ha b hb hab
    have aux {j} (hj : j ∈ s) : Disjoint K (P.L j) := hK.disjoint.mono_right (P.routed j hj).2
    by_cases hai : a = i
    · subst a
      simpa only [L, if_pos rfl, if_neg hab.symm] using aux ((mem_insert.mp hb).resolve_left hab.symm)
    have has := (mem_insert.mp ha).resolve_left hai
    by_cases hbi : b = i
    · subst b
      simpa only [L, if_pos rfl, if_neg hai] using (aux has).symm
    · simpa only [L, if_neg hai, if_neg hbi] using
        P.disjoint a has b ((mem_insert.mp hb).resolve_left hbi) hab
  · calc
      _ ≤ P.used.edgeFinset.card + K.edgeFinset.card := by
        simp only [edgeFinset_sup]
        exact card_union_le ..
      _ ≤ s.card * len + len := Nat.add_le_add P.size hK.size
      _ = _ := by rw [card_insert_of_notMem hi, Nat.succ_mul]
  · intro v hv
    calc
      _ ≤ P.used.degree v + K.degree v := by
        rw [← card_neighborFinset_eq_degree, neighborFinset_sup]
        exact card_union_le ..
      _ ≤ _ + (if x i = v ∨ y i = v then 1 else 0) := Nat.add_le_add (P.load v hv) (hK.load v hv)
      _ = _ := by rw [filter_insert]; split_ifs <;> simp [hi]

set_option exponentiation.threshold 1220

/-- Discard the high-degree hub vertices and the previously used neighbors
of the two ports. The handshake bound on the former only needs the number of
used edges, independently of the number of vertices in the cluster. -/
private theorem forbidden {t : ℕ} (ht : 4 ≤ t) (U : Finset V) (used : SimpleGraph V) (x y : V)
    (he : used.edgeFinset.card ≤ t^1220) (hx : used.degree x ≤ t^400) (hy : used.degree y ≤ t^400) :
    ∃ bad : Finset V, bad.card ≤ t^600 ∧ (∀ z ∈ U \ bad, used.degree z ≤ t^700) ∧
      ∀ z ∈ U \ bad, ¬used.Adj x z ∧ ¬used.Adj y z := by
  classical
  let H := U.filter (fun z => t^700 < used.degree z)
  have ht₀ : 0 < t := by omega
  have hH : H.card ≤ 2 * t^520 := by
    refine Nat.le_of_mul_le_mul_right (c := t^700) ?_ (Nat.pow_pos ht₀)
    calc
      H.card * t^700 = ∑ _ ∈ H, t^700 := by simp
      _ ≤ ∑ z ∈ H, used.degree z := sum_le_sum fun _ hz => (mem_filter.mp hz).2.le
      _ ≤ ∑ z, used.degree z := sum_le_sum_of_subset (subset_univ _)
      _ = 2 * used.edgeFinset.card := used.sum_degrees_eq_twice_card_edges
      _ ≤ 2 * t^1220 := Nat.mul_le_mul_left _ he
      _ = 2 * t^520 * t^700 := by rw [Nat.mul_assoc, ← pow_add]
  let bad := H ∪ used.neighborFinset x ∪ used.neighborFinset y
  have outside {z} (hz : z ∈ U \ bad) : z ∉ H ∧ ¬used.Adj x z ∧ ¬used.Adj y z := by
    simpa only [bad, mem_union, not_or, mem_neighborFinset, and_assoc] using (mem_sdiff.mp hz).2
  refine ⟨bad, ?_, ?_, fun _ hz => (outside hz).2⟩
  · have mono {i j : ℕ} (h : i ≤ j) : t^i ≤ t^j := Nat.pow_le_pow_right ht₀ h
    calc
      bad.card ≤ (H ∪ used.neighborFinset x).card + used.degree y := card_union_le ..
      _ ≤ (H.card + used.degree x) + used.degree y := Nat.add_le_add_right (card_union_le ..) _
      _ ≤ (2 * t^520 + t^520) + t^520 := Nat.add_le_add
        (Nat.add_le_add hH (hx.trans (mono (by decide)))) (hy.trans (mono (by decide)))
      _ = 4 * t^520 := by omega
      _ ≤ t * t^520 := Nat.mul_le_mul_right _ ht
      _ = t^521 := (pow_succ' t 520).symm
      _ ≤ t^600 := mono (by decide)
  · intro z hz
    exact le_of_not_gt fun h => (outside hz).1 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, h⟩)

/-- Greedily route a family of bounded-load requests from a single-path oracle
for this fixed bank. Equal endpoints require no edge. -/
theorem canSwitch_of_paths {t : ℕ} (ht : 4 ≤ t) {G : SimpleGraph V} {C U : Finset V}
    (paths : ∀ (x y : V), x ∈ C \ U → y ∈ C \ U → x ≠ y → ∀ (bad : Finset V) (used : SimpleGraph V),
      bad.card ≤ t^600 → (∀ z ∈ U \ bad, used.degree z ≤ t^700) →
      (∀ z ∈ U \ bad, ¬used.Adj x z ∧ ¬used.Adj y z) →
      ∃ p : (G \ used).Walk x y, p.IsPath ∧ p.length ≤ t^100 ∧
        (∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ U) ∧ 2 ≤ p.length) :
    CanSwitch G C U (t^1120) (t^400) := by
  classical
  intro m x y hm hports hload
  have route (s : Finset (Fin m)) : Nonempty (Packing G U x y (t^100) s) := by
    induction s using Finset.induction_on with
    | empty => exact pack_empty ..
    | @insert i s hi ih =>
      obtain ⟨P⟩ := ih
      by_cases heq : x i = y i
      · apply pack_insert P hi (K := ⊥)
        rw [heq]; exact fresh_bot ..
      · have hc : s.card ≤ t^1120 := (s.card_le_univ.trans_eq (Fintype.card_fin m)).trans hm
        have he : P.used.edgeFinset.card ≤ t^1220 := calc
          _ ≤ s.card * t^100 := P.size
          _ ≤ t^1120 * t^100 := Nat.mul_le_mul_right _ hc
          _ = _ := (pow_add t 1120 100).symm
        have hd {v : V} (hv : v ∉ U) : P.used.degree v ≤ t^400 :=
          ((P.load v hv).trans (card_le_card (filter_subset_filter _ (subset_univ s)))).trans (hload v)
        obtain ⟨bad, hb, hd', ha⟩ := forbidden ht U P.used (x i) (y i) he
          (hd (mem_sdiff.mp (hports i).1).2) (hd (mem_sdiff.mp (hports i).2).2)
        obtain ⟨p, hp, hl, hs, h₂⟩ := paths _ _ (hports i).1 (hports i).2 heq bad P.used hb hd' ha
        exact pack_insert P hi (fresh_of_path hp hl hs h₂)
  obtain ⟨P⟩ := route univ
  exact ⟨P.L, fun i => (P.routed i (mem_univ _)).1,
    fun i j hij => P.disjoint i (mem_univ _) j (mem_univ _) hij⟩

/-- Every sufficiently large expanding cluster at this scale has a private
bank which serves all bounded-load request lists, once the bank is fixed. -/
theorem banks : ∀ᶠ t : ℕ in Filter.atTop,
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (C : Finset V),
    C.card ≤ t^1001 → t^950 ≤ C.card → Expands G C (t^950) →
    ∃ U ⊆ C, 1000*U.card ≤ C.card ∧ CanSwitch G C U (t^1120) (t^400) := by
  filter_upwards [hub_levels.{u}, hub_sample.{u}, eventually_ge_atTop 4] with t hlevels hsample ht
  intro V _ G C hmax hmin hexp
  obtain ⟨A, hA, htests, hpaths⟩ := hlevels G C hmax hmin hexp
  obtain ⟨U, hUC, hsmall, hhits⟩ := hsample C A hmax hA htests
  exact ⟨U, hUC, hsmall, canSwitch_of_paths ht (hpaths U hUC hhits)⟩

end Research184
