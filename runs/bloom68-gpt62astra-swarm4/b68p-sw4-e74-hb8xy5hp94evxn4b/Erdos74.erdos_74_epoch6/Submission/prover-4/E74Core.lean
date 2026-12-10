import Submission.E74Zero

/-! Bounded-size witnesses for failure of bicoloring with a given defect on a neighborhood. -/

open SimpleGraph

namespace E74

variable {V : Type*}

private theorem goodMono {G : SimpleGraph V} {D D' : Set V} {k k' : ℕ}
    (hD : D' ⊆ D) (hk : k ≤ k') (h : Good G D k) : Good G D' k' := by
  obtain ⟨c, E, hE, hc⟩ := h
  exact ⟨c, E, hE.trans hk, fun {_ _} hx hy ↦ hc (hD hx) (hD hy)⟩

private theorem goodInsert (G : SimpleGraph V) (u v : V) {D : Set V} {k : ℕ}
    (h : Good (G.deleteEdges {s(u,v)}) D k) : Good G D (k+1) := by
  classical
  obtain ⟨c, E, hE, hc⟩ := h
  refine ⟨c, insert s(u,v) E, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
  intro x y hx hy ha hxy
  by_cases he : s(x,y) = s(u,v)
  · simp [he]
  · apply Finset.mem_insert_of_mem
    exact hc hx hy (SimpleGraph.deleteEdges_adj.mpr ⟨ha, he⟩) hxy

/-- If a route to a center gets broken by deleting one edge, it gets us at least to an
endpoint of the deleted edge. -/
private theorem nearDelete (G : SimpleGraph V) (r : ℕ) (B : Finset V) (x y : V)
    [DecidableEq V] :
    Near G r B ⊆ Near (G.deleteEdges {s(x,y)}) r (insert x (insert y B)) := by
  intro a ⟨b, hb, p, hp⟩
  suffices H : ∀ {u v : V} (q : G.Walk u v), v ∈ B →
      ∃ c ∈ insert x (insert y B), ∃ q' : (G.deleteEdges {s(x,y)}).Walk u c,
        q'.length ≤ q.length by
    obtain ⟨c, hc, q, hq⟩ := H p hb
    exact ⟨c, hc, q, hq.trans hp⟩
  intro u v q
  induction q with
  | @nil a => exact fun ha ↦ ⟨a, by simp [ha], .nil, le_rfl⟩
  | @cons a b c hab q ih =>
    intro hc
    by_cases h : s(a,b) = s(x,y)
    · have ha : a = x ∨ a = y := (Sym2.eq_iff.mp h).imp And.left And.left
      exact ⟨a, ha.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h]), .nil, Nat.zero_le _⟩
    · obtain ⟨d, hd, q', hq'⟩ := ih hc
      exact ⟨d, hd, q'.cons (deleteEdges_adj.mpr ⟨hab, h⟩), Nat.succ_le_succ hq'⟩

private def recBound (r : ℕ) : ℕ → ℕ → ℕ
  | 0, m => (2^m)*(2*r+2)
  | k+1, m =>
    let t := (2^m)*(2*r+2)
    t + (t*t) * recBound r k (m+2)

/-- Cardinality bound for witnesses: number of vertices needed to witness that `k` exceptional
edges do not suffice, on a radius-`r` neighborhood of `m` centers. -/
def wbound (r m k : ℕ) : ℕ := recBound r k m

private theorem nearObstruction (G : SimpleGraph V) (r m k : ℕ) (B : Finset V) (hB : B.card ≤ m)
    (h : ¬Good G (Near G r B) k) :
    ∃ W : Finset V, W.card ≤ wbound r m k ∧ ¬Good G (W : Set V) k := by
  classical
  induction k generalizing G m B with
  | zero => exact near_obstruction_zero G r m B hB h
  | succ k ih =>
    obtain ⟨T, hTcard, hT⟩ := near_obstruction_zero G r m B hB (fun h0 ↦ h (goodMono Set.Subset.rfl (Nat.zero_le _) h0))
    -- For each possible bad edge inside `T`, use the witness at depth `k` after deleting it.
    have child (p : V × V) : ∃ W : Finset V, W.card ≤ wbound r (m+2) k ∧
        ¬ Good (G.deleteEdges {s(p.1,p.2)}) (W : Set V) k := by
      apply ih (G.deleteEdges {s(p.1,p.2)}) (m+2) (insert p.1 (insert p.2 B))
      · have h₁ := Finset.card_insert_le p.1 (insert p.2 B)
        have h₂ := Finset.card_insert_le p.2 B
        omega
      · exact fun h' ↦ h <| goodInsert G p.1 p.2 <| goodMono (nearDelete G r B p.1 p.2) le_rfl h'
    choose U hUcard hU using child
    let K := T ∪ (T ×ˢ T).biUnion U
    have hTK : T ⊆ K := Finset.subset_union_left
    have hUK {p : V × V} (hp : p ∈ T ×ˢ T) : U p ⊆ K :=
      (Finset.subset_biUnion_of_mem U hp).trans Finset.subset_union_right
    refine ⟨K, ?_, ?_⟩
    · calc K.card ≤ T.card + ((T ×ˢ T).biUnion U).card := Finset.card_union_le ..
          _ ≤ T.card + (T ×ˢ T).card * wbound r (m+2) k := by
              gcongr
              exact Finset.card_biUnion_le_card_mul _ _ _ (fun p _ ↦ hUcard p)
          _ ≤ wbound r m (k+1) := by
              simp only [Finset.card_product, wbound, recBound]
              gcongr
    · intro ⟨c, E, hE, hc⟩
      have bad : ∃ x ∈ T, ∃ y ∈ T, G.Adj x y ∧ c x = c y := by
        by_contra! hn
        exact hT ⟨c, ∅, by simp, fun {_ _} hx hy ha he ↦ False.elim (hn _ hx _ hy ha he)⟩
      obtain ⟨x, hx, y, hy, ha, he⟩ := bad
      have hmem := hc (hTK hx) (hTK hy) ha he
      apply hU (x,y)
      refine ⟨c, E.erase s(x,y), ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hmem]
        omega
      · intro a b ha' hb' hab h'
        have hp : (x,y) ∈ T ×ˢ T := Finset.mem_product.mpr ⟨hx, hy⟩
        have hd := deleteEdges_adj.mp hab
        exact Finset.mem_erase.mpr ⟨hd.2, hc ((hUK hp) ha') ((hUK hp) hb') hd.1 h'⟩

/-- If every small vertex set admits `k` exceptions, the given bounded neighborhood does too. -/
theorem good_near (G : SimpleGraph V) (r m k : ℕ) (B : Finset V) (hB : B.card ≤ m)
    (hW : ∀ W : Finset V, W.card ≤ wbound r m k → Good G (W : Set V) k) :
    Good G (Near G r B) k := by
  by_contra h
  obtain ⟨W, hcard, hbad⟩ := nearObstruction G r m k B hB h
  exact hbad (hW W hcard)

end E74
