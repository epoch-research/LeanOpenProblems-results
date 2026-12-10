import Submission.Book713.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Physical pages at a spine

Both internal roles take values in the **same** vertex set. In particular,
`pageCover` hits pages by physical vertices, not by vertices of a bipartite cover.
-/
namespace Book713
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

/-- The two internal vertices of a simple alternative `x-a-b-y`. -/
structure Page (G : SimpleGraph V) (x y : V) (t : V × V) : Prop where
  left : G.Adj x t.1
  middle : G.Adj t.1 t.2
  right : G.Adj t.2 y
  fst_ne_right : t.1 ≠ y
  snd_ne_left : t.2 ≠ x

private def supp [DecidableEq V] (t : V × V) : Finset V := {t.1, t.2}

/-- Turn disjoint unordered supports of oriented pages into the injection in `HasBookAt`. -/
private lemma book_of_pages [DecidableEq V] {x y : V} {n : ℕ} (hxy : G.Adj x y)
    (t : Fin n → V × V) (ht : ∀ i, Page G x y (t i))
    (hd : ∀ i j, i ≠ j → Disjoint (supp (t i)) (supp (t j))) : HasBookAt G n x y := by
  let f (p : Fin n × Bool) := if p.2 then (t p.1).2 else (t p.1).1
  have hm (p) : f p ∈ supp (t p.1) := by rcases p with ⟨i, b⟩; cases b <;> simp [f, supp]
  have hf : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have hij : i = j := by
      by_contra h
      exact disjoint_left.mp (hd i j h) (hm (i,b)) (he ▸ hm (j,c))
    subst j
    have hab := (ht i).middle.ne
    cases b <;> cases c <;> simp_all [f, Ne.symm hab]
  refine ⟨hxy, ⟨f, hf⟩, ?_, ?_⟩
  · rintro ⟨i,b⟩
    cases b
    · exact ⟨(ht i).left.ne', (ht i).fst_ne_right⟩
    · exact ⟨(ht i).snd_ne_left, (ht i).right.ne⟩
  · exact fun i => ⟨(ht i).left, (ht i).middle, (ht i).right⟩

variable [Fintype V] [DecidableEq V]

/-- A maximal physical page packing gives a vertex cover of size at most `2*k`
for the simple three-edge alternatives to a given edge. -/
lemma pageCover {k : ℕ} (hG : BookFree G (k+1)) {x y : V} (hxy : G.Adj x y) :
    ∃ U : Finset V, U.card ≤ 2*k ∧ ∀ a b : V, Page G x y (a,b) → a ∈ U ∨ b ∈ U := by
  classical
  let packs : Finset (Finset (V × V)) := (univ : Finset (Finset (V × V))).filter fun (s : Finset (V × V)) =>
    (∀ t ∈ s, Page G x y t) ∧ (s : Set (V × V)).PairwiseDisjoint supp
  have h0 : ∅ ∈ packs := by simp [packs]
  obtain ⟨s, hs, hm⟩ := exists_max_image packs card ⟨_, h0⟩
  obtain ⟨hp, hd⟩ := (mem_filter.mp hs).2
  have hsize : s.card ≤ k := by
    by_contra! h
    obtain ⟨u, hus, hu⟩ := exists_subset_card_eq (show k+1 ≤ s.card by omega)
    let e := (equivFinOfCardEq hu).symm
    apply hG x y
    apply book_of_pages hxy (fun i => (e i).val) (fun i => hp _ (hus (e i).property))
    intro i j hij
    exact hd (hus (e i).property) (hus (e j).property) (fun he => hij (e.injective (Subtype.ext he)))
  refine ⟨s.biUnion supp, ?_, ?_⟩
  · calc
      _ ≤ s.card * 2 := card_biUnion_le_card_mul _ _ _ (fun _ _ => card_le_two)
      _ ≤ 2*k := by omega
  · intro a b hab
    by_contra! h
    have hdis (t) (ht : t ∈ s) : Disjoint (supp (a,b)) (supp t) := by
      apply Finset.disjoint_left.mpr
      intro v hv hvt
      have hvu := mem_biUnion.mpr ⟨t, ht, hvt⟩
      rcases (show v = a ∨ v = b by simpa [supp] using hv) with rfl | rfl
      · exact h.1 hvu
      · exact h.2 hvu
    have hnot : (a,b) ∉ s := fun ht => h.1 <| mem_biUnion.mpr ⟨_, ht, by simp [supp]⟩
    have hin : insert (a,b) s ∈ packs := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro t ht
        rcases mem_insert.mp ht with rfl | h
        · exact hab
        · exact hp _ h
      · rw [coe_insert]
        exact hd.insert (fun t ht _ => hdis t ht)
    have := hm _ hin
    simp [hnot] at this

variable [DecidableRel G.Adj]

@[simp] lemma mem_friends {J : ℕ} {x y z : V} :
    z ∈ friends G J x y ↔ G.Adj y z ∧ z ≠ x ∧ J < (cn G x z).card := by simp [friends]

/-- Even the union of the two oriented friend sets has size at most `k`.
Reserve all selected friend vertices (of either role) before selecting the free
internal vertices; this prevents all cross-role collisions. -/
lemma card_union_friends_le {k J : ℕ} (hG : BookFree G (k+1)) (hJ : 10*(k+1) ≤ J)
    {x y : V} (hxy : G.Adj x y) :
    ((friends G J x y) ∪ (friends G J y x)).card ≤ k := by
  classical
  by_contra! h
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq
    (show k+1 ≤ ((friends G J x y) ∪ (friends G J y x)).card by omega)
  let e := (equivFinOfCardEq hcard).symm
  let z (i : Fin (k+1)) : V := (e i).val
  have hz (i) : z i ∈ s := (e i).property
  have hzi : Function.Injective z := fun _ _ he => e.injective (Subtype.ext he)
  let L (i : Fin (k+1)) : Prop := z i ∈ friends G J x y
  have hR (i) (hL : ¬ L i) : z i ∈ friends G J y x := (mem_union.mp (hs (hz i))).resolve_left hL
  let U := insert x (insert y s)
  have hU : U.card ≤ k+3 := by dsimp [U]; have := card_insert_le x (insert y s); have := card_insert_le y s; omega
  let opts (i : Fin (k+1)) := (if L i then cn G x (z i) else cn G y (z i)) \ U
  have ho (i) : k+1 ≤ (opts i).card := by
    have hmany : J < (if L i then cn G x (z i) else cn G y (z i)).card := by
      split_ifs with hL
      · exact (mem_friends.mp hL).2.2
      · exact (mem_friends.mp (hR i hL)).2.2
    have := card_le_card_sdiff_add_card (s := if L i then cn G x (z i) else cn G y (z i)) (t := U)
    dsimp [opts]
    omega
  obtain ⟨a, ha, ham⟩ := (all_card_le_biUnion_card_iff_existsInjective' opts).mp (by
    intro u
    rcases u.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    · exact (card_le_univ u).trans ((by simpa using ho i : Fintype.card (Fin (k+1)) ≤ (opts i).card).trans
        (card_le_card (subset_biUnion_of_mem opts hi))))
  have haU (i) : a i ∉ U := (mem_sdiff.mp (ham i)).2
  have hax (i) : a i ≠ x := fun h => haU i (h ▸ mem_insert_self ..)
  have hay (i) : a i ≠ y := fun h => haU i (h ▸ mem_insert_of_mem (mem_insert_self ..))
  have haz (i j) : a i ≠ z j := fun h => haU i (h ▸ mem_insert_of_mem (mem_insert_of_mem (hz j)))
  let t (i : Fin (k+1)) : V × V := if L i then (a i,z i) else (z i,a i)
  have hp (i) : Page G x y (t i) := by
    have hc := (mem_sdiff.mp (ham i)).1
    by_cases hi : L i
    · obtain ⟨hyz, hzx, _⟩ := mem_friends.mp hi
      obtain ⟨hxa, hza⟩ := (mem_cn G).mp (show a i ∈ cn G x (z i) by simpa [hi] using hc)
      simpa only [t, if_pos hi] using (show Page G x y (a i, z i) from ⟨hxa,hza.symm,hyz.symm,hay i,hzx⟩)
    · obtain ⟨hxz, hzy, _⟩ := mem_friends.mp (hR i hi)
      obtain ⟨hya, hza⟩ := (mem_cn G).mp (show a i ∈ cn G y (z i) by simpa [hi] using hc)
      simpa only [t, if_neg hi] using (show Page G x y (z i, a i) from ⟨hxz,hza,hya.symm,hzy,hax i⟩)
  apply hG x y (book_of_pages hxy t hp ?_)
  intro i j hij
  have hsupp (m v) : v ∈ supp (t m) ↔ v = a m ∨ v = z m := by
    by_cases hm : L m <;> simp [supp, t, hm, or_comm]
  apply Finset.disjoint_left.mpr
  intro v hvi hvj
  rcases (hsupp _ _).mp hvi with rfl | rfl <;> rcases (hsupp _ _).mp hvj with h | h
  · exact hij (ha h)
  · exact haz i j h
  · exact haz j i h.symm
  · exact hij (hzi h)

/-- The one-sided friend bound at a dart. -/
lemma card_friends_le {k J : ℕ} (hG : BookFree G (k+1)) (hJ : 10*(k+1) ≤ J)
    {x y : V} (hxy : G.Adj x y) : (friends G J x y).card ≤ k :=
  (card_le_card subset_union_left).trans (card_union_friends_le hG hJ hxy)

end Book713
