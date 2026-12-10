import Submission.Local

/-! Finite certificates for failure of bounded edge deletion. -/

namespace E74

open SimpleGraph

/-- A failed repair of budget `k + 1` needs one bad root of size at most `R`
and at most `R * R` certificates for repairs of budget `k`. -/
def certBound (k R : ℕ) : ℕ :=
  match k with
  | 0 => R
  | n + 1 => R + R * R * certBound n R

variable {V : Type*}

private lemma badRoot {G : SimpleGraph V} {k R : ℕ}
    (h : ∀ D : Finset (Sym2 V), D.card ≤ k → ¬ SmallGood (G.deleteEdges (D : Set _)) R) :
    ∃ W : Finset V, W.card ≤ R ∧ ¬ BicolOn G (W : Set V) := by
  simpa only [Finset.coe_empty, deleteEdges_empty, SmallGood, not_forall, exists_prop]
    using h ∅ (by simp)

/-- A coloring after deletion could also color the original graph on `W` unless
some pair internal to `W` was deleted. -/
private lemma hitsRoot {G : SimpleGraph V} {W : Set V} {D : Set (Sym2 V)}
    (hbad : ¬ BicolOn G W) (hfix : BicolOn (G.deleteEdges D) W) :
    ∃ x ∈ W, ∃ y ∈ W, s(x, y) ∈ D := by
  by_contra h
  obtain ⟨c, hc⟩ := hfix
  apply hbad
  refine ⟨c, ?_⟩
  intro x y hx hy hxy
  exact hc hx hy <| deleteEdges_adj.mpr ⟨hxy, fun he => h ⟨x, hx, y, hy, he⟩⟩

private lemma deletePair_then_delete [DecidableEq (Sym2 V)] (G : SimpleGraph V)
    (e : Sym2 V) (D : Finset (Sym2 V)) :
    (G.deleteEdges {e}).deleteEdges (D : Set _) = G.deleteEdges (↑(insert e D) : Set _) := by
  rw [deleteEdges_deleteEdges, Finset.coe_insert, Set.singleton_union]

private theorem exists_obstruction (G : SimpleGraph V) (k R : ℕ)
    (h : ∀ D : Finset (Sym2 V), D.card ≤ k → ¬ SmallGood (G.deleteEdges (D : Set _)) R) :
    ∃ U : Finset V, U.card ≤ certBound k R ∧ ∀ D : Finset (Sym2 V), D.card ≤ k →
      ¬ BicolOn (G.deleteEdges (D : Set _)) (U : Set V) := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨W, hWR, hW⟩ := badRoot h
    refine ⟨W, hWR, ?_⟩
    intro D hD
    have hempty : D = ∅ := by simpa using hD
    simpa only [hempty, Finset.coe_empty, deleteEdges_empty] using hW
  | succ k ih =>
    obtain ⟨W, hWR, hW⟩ := badRoot h
    -- Committing to any one pair still leaves the remaining budget insufficient.
    have branch (p : V × V) := ih (G.deleteEdges {s(p.1, p.2)}) (by
      intro D hD
      rw [deletePair_then_delete]
      exact h _ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hD)))
    choose C hsize hbad using branch
    let P := W ×ˢ W
    refine ⟨W ∪ P.biUnion C, ?_, ?_⟩
    · calc
        _ ≤ W.card + (P.biUnion C).card := Finset.card_union_le _ _
        _ ≤ R + P.card * certBound k R := Nat.add_le_add hWR
          (Finset.card_biUnion_le_card_mul P C _ fun p _ => hsize p)
        _ ≤ certBound (k + 1) R := by
          change R + (W ×ˢ W).card * certBound k R ≤ R + R * R * certBound k R
          rw [Finset.card_product]
          gcongr
    · intro D hD hfix
      have hfixW : BicolOn (G.deleteEdges (D : Set _)) (W : Set V) :=
        hfix.mono le_rfl (Finset.coe_subset.mpr Finset.subset_union_left)
      obtain ⟨x, hx, y, hy, he⟩ := hitsRoot hW hfixW
      have herase : (D.erase s(x, y)).card ≤ k := by
        rw [Finset.card_erase_of_mem he]
        omega
      apply hbad (x, y) (D.erase s(x, y)) herase
      rw [deletePair_then_delete, Finset.insert_erase he]
      have hp : (x, y) ∈ P := Finset.mk_mem_product hx hy
      exact hfix.mono le_rfl (Finset.coe_subset.mpr <|
        (Finset.subset_biUnion_of_mem C hp).trans Finset.subset_union_right)

/-- If every set up to the certificate bound has its own repair, then a single
repair of the same budget works on all sets of size at most `R`. -/
theorem globalDeletion {V : Type*} (G : SimpleGraph V) (k R : ℕ)
    (h : ∀ U : Finset V, U.card ≤ certBound k R → ∃ D : Finset (Sym2 V), D.card ≤ k ∧
      BicolOn (G.deleteEdges (D : Set (Sym2 V))) (U : Set V)) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧ SmallGood (G.deleteEdges (D : Set (Sym2 V))) R := by
  by_contra hn
  obtain ⟨U, hU, hbad⟩ := exists_obstruction G k R (fun D hD hgood => hn ⟨D, hD, hgood⟩)
  obtain ⟨D, hD, hfix⟩ := h U hU
  exact hbad D hD hfix

end E74
