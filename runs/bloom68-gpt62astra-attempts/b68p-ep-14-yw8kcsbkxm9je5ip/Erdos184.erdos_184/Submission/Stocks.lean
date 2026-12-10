import Submission.StocksPairs

/-! # Bridge stocks and homogeneous body tags

`exists_stocks` holds for every `t ≥ 2`. Give an active terminal the least
class index reachable from its own in the strong-pair graph. After removing
marked vertices and fringe edges, two neighbors of a low vertex witness a
surviving bridge, so their indices have the same representative. This lets us
assign a single tag to the low vertex. Equal tags on active terminals give a
simple class path, with at most `t^2` vertices including its endpoints.
-/

namespace EG184.Local
namespace StocksBuild

variable {t : ℕ} {A S : Finset ℕ} {E : Edges} {C : Classes t A S E}

private lemma reach_some (G : SimpleGraph ℕ) (i : ℕ) : ∃ j, G.Reachable i j := ⟨i, .rfl⟩

private noncomputable def rep (G : SimpleGraph ℕ) (i : ℕ) : ℕ := by
  classical exact Nat.find (reach_some G i)

private lemma rep_eq_iff (G : SimpleGraph ℕ) {i j : ℕ} : rep G i = rep G j ↔ G.Reachable i j := by
  classical
  have hr (k : ℕ) : G.Reachable k (rep G k) := Nat.find_spec (reach_some G k)
  have least {k m : ℕ} (h : G.Reachable k m) : rep G k ≤ m := Nat.find_min' (reach_some G k) h
  constructor
  · intro h
    have hir : G.Reachable i (rep G j) := h ▸ hr i
    exact hir.trans (hr j).symm
  · intro h
    exact le_antisymm (least (h.trans (hr j))) (least (h.symm.trans (hr i)))

private lemma walk_below {G : SimpleGraph ℕ} {r i j : ℕ} (hG : ∀ {u v}, G.Adj u v → v < r)
    (p : G.Walk i j) (hi : i < r) : ∀ z ∈ p.support, z < r := by
  induction p with
  | nil => simpa using hi
  | cons he _ ih => simpa using And.intro hi (ih (hG he))

private lemma short_hops {i j : ℕ} (hi : i < t^2) (hr : (graph C).Reachable i j) :
    ∃ p : Word, p ≠ [] ∧ p.headD 0 = i ∧ p.getLastD 0 = j ∧ p.length ≤ t^2 ∧
      p.IsChain (graph C).Adj := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  refine ⟨p.support, p.support_ne_nil, ?_, ?_, ?_, p.isChain_adj_support⟩
  · simp [List.head?_eq_some_head p.support_ne_nil]
  · simp [List.getLast?_eq_some_getLast p.support_ne_nil]
  · rw [← List.toFinset_card_of_nodup hp.support_nodup]
    have sub : p.support.toFinset ⊆ Finset.range (t^2) := fun z hz =>
      Finset.mem_range.mpr (walk_below (fun he => (link_lt he).2) p hi z (List.mem_toFinset.mp hz))
    simpa only [Finset.card_range] using Finset.card_le_card sub

private lemma active_of_unmarked {x : ℕ} (hx : x ∈ S) (hm : x ∉ marked C) : x ∈ S \ C.hubs :=
  Finset.mem_sdiff.mpr ⟨hx, fun h => hm (marked_hubs C h)⟩

/-- `x` is a terminal still adjacent to `z` after both kinds of deletion.
We test that `z` itself is unmarked when we use this predicate. -/
private def Neighbor (C : Classes t A S E) (z x : ℕ) : Prop :=
  x ∈ S \ C.hubs ∧ x ∉ marked C ∧ s(x,z) ∈ E \ fringe C

private noncomputable def tag (C : Classes t A S E) (z : ℕ) : ℕ := by
  classical
  exact if z ∈ S then rep (graph C) (C.idx z)
    else if h : ∃ x, Neighbor C z x then rep (graph C) (C.idx h.choose) else 0

private lemma tag_high {x : ℕ} (hx : x ∈ S) : tag C x = rep (graph C) (C.idx x) := by
  classical simp only [tag, if_pos hx]

private lemma direct_reach {x y : ℕ} (hSA : S ⊆ A) (hl : Loopless E)
    (hx : x ∈ S \ C.hubs) (hy : y ∈ S \ C.hubs) (he : s(x,y) ∈ E \ fringe C)
    (hmx : x ∉ marked C) (hmy : y ∉ marked C) : (graph C).Reachable (C.idx x) (C.idx y) := by
  obtain ⟨heE, heF⟩ := Finset.mem_sdiff.mp he
  have hne : x ≠ y := by rintro rfl; exact hl x heE
  have hw := Bridge.direct hx hy rfl rfl hne heE
  exact reach_of_clean hSA (C.idx_lt _ hx) (C.idx_lt _ hy) hw (by simp [hmx, hmy])
    (by simp [edges_pair, heF])

/-- Two surviving terminal neighbors of a low vertex cannot be in different
strong components: if distinct they exhibit a surviving two-edge bridge. -/
private lemma neighbor_reach {z x y : ℕ} (hSA : S ⊆ A) (hs : Supported A E)
    (hz : z ∉ S) (hm : z ∉ marked C) (hx : Neighbor C z x) (hy : Neighbor C z y) :
    (graph C).Reachable (C.idx x) (C.idx y) := by
  by_cases hxy : x = y
  · subst y; exact .rfl
  have hzy : s(z,y) ∈ E \ fringe C := Sym2.eq_swap ▸ hy.2.2
  obtain ⟨he₁, hf₁⟩ := Finset.mem_sdiff.mp hx.2.2
  obtain ⟨he₂, hf₂⟩ := Finset.mem_sdiff.mp hzy
  have hzA := hs _ he₁ _ (Sym2.mem_mk_right x z)
  have hw := Bridge.viaLow hx.1 hy.1 (Finset.mem_sdiff.mpr ⟨hzA, hz⟩) rfl rfl hxy he₁ he₂
  exact reach_of_clean hSA (C.idx_lt _ hx.1) (C.idx_lt _ hy.1) hw
    (by simp [hm, hx.2.1, hy.2.1]) (by simp [edges_triple, hf₁, hf₂])

private lemma tag_of_neighbor {z x : ℕ} (hSA : S ⊆ A) (hs : Supported A E)
    (hz : z ∉ S) (hm : z ∉ marked C) (hx : Neighbor C z x) : tag C z = rep (graph C) (C.idx x) := by
  classical
  have ex : ∃ y, Neighbor C z y := ⟨x, hx⟩
  rw [tag, if_neg hz, dif_pos ex]
  exact (rep_eq_iff _).mpr (neighbor_reach hSA hs hz hm ex.choose_spec hx)

private lemma body (C : Classes t A S E) (hSA : S ⊆ A) (hs : Supported A E) (hl : Loopless E)
    (hc : Covers S E) (x y : ℕ) (he : s(x,y) ∈ E \ fringe C) (hmx : x ∉ marked C)
    (hmy : y ∉ marked C) : tag C x = tag C y := by
  by_cases hxS : x ∈ S
  · have hx := active_of_unmarked hxS hmx
    rw [tag_high hxS]
    by_cases hyS : y ∈ S
    · rw [tag_high hyS]
      exact (rep_eq_iff _).mpr (direct_reach hSA hl hx (active_of_unmarked hyS hmy) he hmx hmy)
    · exact (tag_of_neighbor hSA hs hyS hmy ⟨hx, hmx, he⟩).symm
  · obtain ⟨v, hvS, hv⟩ := hc _ (Finset.mem_sdiff.mp he).1
    have hyS : y ∈ S := by
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact (hxS hvS).elim
      · exact hvS
    rw [tag_high hyS]
    exact tag_of_neighbor hSA hs hxS hmx ⟨active_of_unmarked hyS hmy, hmy, Sym2.eq_swap ▸ he⟩

/-- The packing and tagging argument only requires the cover, not degree or
order estimates. The threshold `2` absorbs the constants in the union bounds. -/
theorem stocks_of_cover (C : Classes t A S E) (ht : 2 ≤ t) (hSA : S ⊆ A)
    (hs : Supported A E) (hl : Loopless E) (hc : Covers S E) : Nonempty (Stocks t A S E C) := by
  refine ⟨{ marked := marked C, marked_sub := marked_sub C hSA, marked_hubs := marked_hubs C,
            marked_card := marked_card C ht hSA, fringe := fringe C, fringe_card := fringe_card C ht,
            fringe_sub := fringe_sub C hSA, tag := tag C, same := ?_, body := body C hSA hs hl hc,
            link := (graph C).Adj, link_lt := link_lt, bank := bank C, ok := bank_ok hSA, hops := ?_ }⟩
  · intro x hx y hy h
    rw [tag_high (Finset.mem_sdiff.mp hx).1, tag_high (Finset.mem_sdiff.mp hy).1, h]
  · intro x hx y hy h
    rw [tag_high (Finset.mem_sdiff.mp hx).1, tag_high (Finset.mem_sdiff.mp hy).1] at h
    exact short_hops (C.idx_lt _ hx) ((rep_eq_iff _).mp h)

end StocksBuild

/-- Existence of stocks for a local piece at integer scale `t ≥ 2`. -/
theorem exists_stocks {t : ℕ} (ht : 2 ≤ t) {A S : Finset ℕ} {E : Edges}
    (_hlo : t^1000 ≤ A.card) (_hhi : A.card ≤ 2*t^1000) (hs : Supported A E)
    (hl : Loopless E) (hSA : S ⊆ A) (hc : Covers S E) (C : Classes t A S E) :
    Nonempty (Stocks t A S E C) := StocksBuild.stocks_of_cover C ht hSA hs hl hc

/-- Eventual form with an absolute threshold, uniform over the piece and its
terminal class certificate. -/
theorem eventually_exists_stocks : ∀ᶠ t : ℕ in Filter.atTop,
    ∀ (A S : Finset ℕ) (E : Edges), t^1000 ≤ A.card → A.card ≤ 2*t^1000 →
      Supported A E → Loopless E → S ⊆ A → Covers S E →
      ∀ C : Classes t A S E, Nonempty (Stocks t A S E C) :=
  Filter.eventually_atTop.mpr ⟨2, fun _ ht _ _ _ => exists_stocks ht⟩

end EG184.Local
