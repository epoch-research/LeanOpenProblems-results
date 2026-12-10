import Submission.EGCost
import Submission.CompressDefs

/-!
# Edge partitions and list packings

The budget in `EG.Admits` counts exactly the pieces counted by `Local.Packing.size`.
At the level of edges, `Packing.eq_edges` is a multiset identity: its multiplicities
are what ensure that the finite partition has no overlap. Neither the vertex type
nor the support of the edges needs to be specified by a `Fintype`.
-/

namespace Erdos184.PackingTransfer

variable {V : Type*}

/-- The closing step in `cycleEdges` is precisely the wraparound in `cycEdges`. -/
theorem cycleEdges_eq_toFinset [DecidableEq (Sym2 V)] (l : List V) :
    EG.cycleEdges l = (Local.cycEdges l).toFinset := by
  have ht : (l ++ l.take 1).tail = l.rotate 1 := by cases l <;> simp
  have hz : (l ++ l.take 1).zip (l.rotate 1) = l.zip (l.rotate 1) := by
    simpa using List.zip_append (l₁ := l) (r₁ := l.take 1) (l₂ := l.rotate 1) (r₂ := []) (by simp)
  ext e
  simp only [EG.cycleEdges, EG.walkEdges, ht, hz, List.map_zip_eq_zipWith, Local.cycEdges,
    List.mem_toFinset]
  rfl

private theorem cycEdges_eq_ofFn (l : List V) [NeZero l.length] :
    Local.cycEdges l = List.ofFn (fun i : Fin l.length => s(l.get i, l.get (i + 1))) := by
  apply List.ext_getElem (by simp [Local.cycEdges])
  intro i hi hj
  simp [Local.cycEdges, Fin.add_def, Nat.add_mod_mod]

/-- Starting at distinct positions yields distinct unordered edges. Reversal could
only identify two starts if advancing by two steps fixed a position. -/
theorem nodup_cycEdges {l : List V} (hn : l.Nodup) (hl : 3 ≤ l.length) :
    (Local.cycEdges l).Nodup := by
  have : NeZero l.length := ⟨by omega⟩
  rw [cycEdges_eq_ofFn, List.nodup_ofFn]
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
  · exact hn.injective_get h₁
  · have hij : i = j + 1 := hn.injective_get h₁
    have hji : i + 1 = j := hn.injective_get h₂
    have h : j + (1 + 1) = j := by rw [← add_assoc, ← hij, hji]
    have hnat := congrArg Fin.val (add_eq_left.mp h)
    simp [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (show 1 < l.length by omega),
      Nat.mod_eq_of_lt (show 2 < l.length by omega)] at hnat

/-- The finite cycle part retains every occurrence of the proper cyclic edge list. -/
theorem cycleEdges_val {l : List V} (hn : l.Nodup) (hl : 3 ≤ l.length) :
    (EG.cycleEdges l).val = (Local.cycEdges l : Multiset (Sym2 V)) := by
  classical
  rw [cycleEdges_eq_toFinset, List.toFinset_val, List.dedup_eq_self.mpr (nodup_cycEdges hn hl)]

/-- A proper cycle has one edge for every vertex in its list. -/
theorem card_cycleEdges {l : List V} (hn : l.Nodup) (hl : 3 ≤ l.length) :
    (EG.cycleEdges l).card = l.length := by
  classical
  rw [cycleEdges_eq_toFinset, List.toFinset_card_of_nodup (nodup_cycEdges hn hl)]
  simp [Local.cycEdges]

/-- Recover a finite family of pieces by separating off the head cycle. The
nodup multiset `E.val` forces that cycle to be disjoint from all remaining edges. -/
theorem admits_of_packing {E : Finset (Sym2 V)} (p : Local.Packing E) :
    EG.Admits E p.size := by
  classical
  obtain ⟨cs, S, proper, eqE⟩ := p
  change EG.Admits E (cs.length + S.card)
  induction cs generalizing E with
  | nil =>
    obtain rfl : S = E := Finset.eq_of_veq (by simpa using eqE)
    simpa using EG.admits_card S
  | cons c cs ih =>
    obtain ⟨hc, h3⟩ := proper c List.mem_cons_self
    let m : Multiset (Sym2 V) := (cs.flatMap Local.cycEdges : Multiset _) + S.val
    have he : (EG.cycleEdges c).val + m = E.val := by
      simpa only [cycleEdges_val hc h3, m, List.flatMap_cons, ← Multiset.coe_add, add_assoc] using eqE
    have hn := Multiset.nodup_add.mp (he.symm ▸ E.nodup)
    let F : Finset (Sym2 V) := ⟨m, hn.2.1⟩
    have hd : Disjoint (EG.cycleEdges c) F := Finset.disjoint_val.mp hn.2.2
    have hu : EG.cycleEdges c ∪ F = E := by
      rw [← Finset.disjUnion_eq_union _ _ hd]
      exact Finset.eq_of_veq he
    have ht := ih (E := F) (fun l hl => proper l (.tail _ hl)) rfl
    have ha := (EG.isPiece_cycleEdges hc h3).admits_one.union ht hd
    simpa only [hu, List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ha

private theorem val_union {α : Type*} [DecidableEq α] {X Y : Finset α} (h : Disjoint X Y) :
    (X ∪ Y).val = X.val + Y.val := by
  rw [← Finset.disjUnion_eq_union X Y h, Finset.disjUnion_val]

private theorem singles_subset {E : Finset (Sym2 V)} (p : Local.Packing E) : p.singles ⊆ E := by
  intro e he
  change e ∈ E.val
  rw [← p.eq_edges]
  exact Multiset.mem_add.mpr (Or.inr he)

/-- Concatenate the two cycle lists and take the disjoint union of the singletons. -/
private theorem join_packings [DecidableEq (Sym2 V)] {E F : Finset (Sym2 V)}
    (p : Local.Packing E) (q : Local.Packing F) (hd : Disjoint E F) :
    ∃ r : Local.Packing (E ∪ F), r.size = p.size + q.size := by
  have hs := hd.mono (singles_subset p) (singles_subset q)
  let r : Local.Packing (E ∪ F) := {
    cycles := p.cycles ++ q.cycles
    singles := p.singles ∪ q.singles
    proper := fun l hl => (List.mem_append.mp hl).elim (p.proper l) (q.proper l)
    eq_edges := by
      rw [List.flatMap_append, ← Multiset.coe_add, val_union hs, val_union hd,
        ← p.eq_edges, ← q.eq_edges]
      ac_rfl }
  refine ⟨r, ?_⟩
  simp only [r, Local.Packing.size, List.length_append, Finset.card_union_of_disjoint hs]
  omega

private theorem packing_of_piece {A : Finset (Sym2 V)} (h : EG.IsPiece A) :
    ∃ p : Local.Packing A, p.size = 1 := by
  rcases h with ha | ⟨l, hn, hl, rfl⟩
  · let p : Local.Packing A := ⟨[], A, by simp, by simp⟩
    exact ⟨p, by simpa [p, Local.Packing.size] using ha⟩
  · let p : Local.Packing (EG.cycleEdges l) :=
      ⟨[l], ∅, by simpa using And.intro hn hl, by simp [cycleEdges_val hn hl]⟩
    exact ⟨p, by simp [p, Local.Packing.size]⟩

open scoped Classical in
private theorem packing_of_family (D : Finset (Finset (Sym2 V)))
    (hp : ∀ A ∈ D, EG.IsPiece A) (hd : (D : Set (Finset (Sym2 V))).PairwiseDisjoint id) :
    ∃ p : Local.Packing (D.biUnion id), p.size = D.card := by
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨⟨[], ∅, by simp, by simp⟩, by simp [Local.Packing.size]⟩
  | insert A D hA ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hA] at hd
    obtain ⟨p, hp₁⟩ := packing_of_piece (hp A (Finset.mem_insert_self A D))
    obtain ⟨q, hq⟩ := ih (fun B hB => hp B (Finset.mem_insert_of_mem hB)) hd.1
    have hdis : Disjoint A (D.biUnion id) := (Finset.disjoint_biUnion_right _ _ _).mpr hd.2
    obtain ⟨r, hr⟩ := join_packings p q hdis
    rw [Finset.biUnion_insert, id_eq, Finset.card_insert_of_notMem hA]
    exact ⟨r, by rw [hr, hp₁, hq, Nat.add_comm]⟩

/-- A particular partition gives a packing with exactly its number of parts. -/
theorem exists_packing_of_partition {D : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)}
    (hp : ∀ A ∈ D, EG.IsPiece A) (h : EG.Partitions D E) :
    ∃ p : Local.Packing E, p.size = D.card := by
  obtain ⟨hd, rfl⟩ := h
  exact packing_of_family D hp hd

/-- An admitted budget can be met by an actual list packing. -/
theorem exists_packing_of_admits {E : Finset (Sym2 V)} {k : ℕ} (h : EG.Admits E k) :
    ∃ p : Local.Packing E, p.size ≤ k := by
  obtain ⟨D, hp, hpart, hk⟩ := h
  obtain ⟨p, he⟩ := exists_packing_of_partition hp hpart
  exact ⟨p, he.trans_le hk⟩

/-- The two representations admit precisely the same size budgets. -/
theorem admits_iff_exists_packing {E : Finset (Sym2 V)} {k : ℕ} :
    EG.Admits E k ↔ ∃ p : Local.Packing E, p.size ≤ k :=
  ⟨exists_packing_of_admits, fun ⟨p, hp⟩ => (admits_of_packing p).mono hp⟩

/-- Every packing gives an upper bound for the minimum partition cost. -/
theorem cost_le_size {E : Finset (Sym2 V)} (p : Local.Packing E) : EG.cost E ≤ p.size :=
  EG.cost_le_of_admits (admits_of_packing p)

/-- The minimum partition cost is attained by a packing. -/
theorem exists_packing_size_eq_cost (E : Finset (Sym2 V)) :
    ∃ p : Local.Packing E, p.size = EG.cost E := by
  obtain ⟨p, hp⟩ := exists_packing_of_admits (EG.cost_admits E)
  exact ⟨p, Nat.le_antisymm hp (cost_le_size p)⟩

end Erdos184.PackingTransfer
